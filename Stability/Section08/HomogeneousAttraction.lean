import Stability.Section02.Homogeneous
import Stability.Section02.Polynomial

/-!
# Attraction for homogeneous fields

A solution from a small multiple of a point determines the solution from
the point itself. For even degree a reflection in space and time precludes
attraction at a stable equilibrium.
-/

namespace Stability
open Plane Plane.LocalFlow Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {d : ℕ}

theorem Homogeneous.las_iff_gas (h : Homogeneous d F) : ODE.LAS F ↔ ODE.GAS F := by
  constructor
  · rintro ⟨hs,δ,hδ,ha⟩
    refine ⟨hs, fun x => ?_⟩
    obtain ⟨c,hc'⟩ := exists_gt (‖x‖ / δ)
    have hc : 0 < c := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hc'
    have hx : ‖c⁻¹ • x‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hc]
      exact (div_lt_iff₀ hδ).mp hc'
    obtain ⟨γ,hγ,ht⟩ := ha _ hx
    have hsol := h.dilate hγ hc
    rw [smul_inv_smul₀ hc.ne'] at hsol
    refine ⟨_,hsol,?_⟩
    have he : Tendsto (fun t => c ^ d / c * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    simpa using (ht.comp he).const_smul c
  · exact fun hg => ⟨hg.1,1,one_pos,fun x _ => hg.2 x⟩

variable [FiniteDimensional ℝ E] [CompleteSpace E]

theorem Homogeneous.not_las_even [Nontrivial E] (h : Homogeneous d F) (hd : Even d)
    (hf : LocallyLipschitz F) (hz : F 0 = 0) : ¬ ODE.LAS F := by
  intro hl
  have hg := (realizes_lip hf hz).gas.mpr (h.las_iff_gas.mp hl)
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  obtain ⟨δ,hδ,hstay⟩ := hg.1 ‖x‖ (norm_pos_iff.mpr hx)
  obtain ⟨T,hT,ht⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hg.2 x).2.eventually (Metric.ball_mem_nhds 0 hδ))).exists
  obtain ⟨γ,hγ⟩ := (show Live F x T from (hg.2 x).1 T hT)
  have hneg (z : E) : F (-z) = F z := by
    simpa [hd.neg_one_pow] using h (-1) z
  have hrev : Arc F (-γ T) T (fun s => -γ (T-s)) := by
    refine ⟨by simp, fun s hs => ?_⟩
    simpa [hneg] using! ((hγ.reverse hT).solve s hs).neg
  have hsmall : ‖-γ T‖ < δ := by
    rw [norm_neg, ← hγ.value hf]
    exact mem_ball_zero_iff.mp ht
  have hb : ‖run F (-γ T) T‖ < ‖x‖ := (hstay _ hsmall _ hT).2
  rw [hrev.value hf, sub_self, hγ.start, norm_neg] at hb
  exact lt_irrefl _ hb

theorem Homogeneous.not_gas_even [Nontrivial E] (h : Homogeneous d F) (hd : Even d)
    (hf : LocallyLipschitz F) (hz : F 0 = 0) : ¬ ODE.GAS F :=
  fun hg => h.not_las_even hd hf hz (h.las_iff_gas.mpr hg)

/-- Rescale a single successful unit-ball test to any positive radius.
Every arc used here has finite duration. -/
private theorem half_ball (h : Homogeneous d F)
    (hf : LocallyLipschitz F) (hz : F 0 = 0) {T : ℝ} (ht : 0 < T)
    (he : (evolution_lip hf hz).Enters 1 (1 / 2) T) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ (evolution_lip hf hz).Enters c (c / 2) t := by
  let a := c ^ d / c
  have ha : 0 < a := by unfold a; positivity
  refine ⟨T / a, by positivity, fun x hx => ?_⟩
  have hy : ‖c⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc, mul_one]
    exact hx
  obtain ⟨⟨γ,hγ⟩,hbound⟩ := he _ hy
  have hscaled : Arc F x (T / a) (fun s => c • γ (a * s)) := by
    refine ⟨by simp [hγ.start, smul_inv_smul₀ hc.ne'], fun s hs => ?_⟩
    rw [uIcc_of_le (by positivity : 0 ≤ T / a)] at hs
    have hm : a * s ∈ uIcc 0 T :=
      mem_uIcc.mpr (.inl ⟨mul_nonneg ha.le hs.1, (le_div_iff₀' ha).mp hs.2⟩)
    have hd := ((hγ.solve _ hm).scomp s ((hasDerivAt_id' s).const_mul a)).const_smul c
    rw [mul_one, smul_smul, show c * a = c ^ d by unfold a; field_simp, ← h c] at hd
    exact hd
  refine ⟨⟨_,hscaled⟩, ?_⟩
  change ‖run F x (T / a)‖ < c / 2
  change ‖run F (c⁻¹ • x) T‖ < 1 / 2 at hbound
  rw [hscaled.value hf, mul_div_cancel₀ _ ha.ne', norm_smul,
    Real.norm_of_nonneg hc.le, ← hγ.value hf]
  linarith [mul_lt_mul_of_pos_left hbound hc]

theorem Homogeneous.gas_iff_entry (h : Homogeneous d F)
    (hf : LocallyLipschitz F) (hz : F 0 = 0) :
    ODE.GAS F ↔ ∃ n : ℕ, (evolution_lip hf hz).Enters 1 (1 / 2) (n + 1) := by
  let f := evolution_lip hf hz
  rw [← (realizes_lip hf hz).gas]
  constructor
  · intro hg
    exact f.enters_nat hg.1 (fun x _ => hg.2 x) (by norm_num)
  rintro ⟨n,hn⟩
  have steps (k : ℕ) : ∃ t : ℝ, 0 < t ∧ f.Enters 1 ((1 / 2) ^ (k+1)) t := by
    induction k with
    | zero => exact ⟨n+1,by positivity,by simpa using hn⟩
    | succ k ih =>
      obtain ⟨t,ht,he⟩ := ih
      obtain ⟨s,hs,hhalf⟩ := half_ball h hf hz (by positivity) hn
        (show (0 : ℝ) < (1 / 2) ^ (k+1) by positivity)
      refine ⟨t+s, add_pos ht hs, fun x hx => ?_⟩
      have hstep := hhalf _ (he x hx).2.le
      have hl := (f.existence x t s ht.le hs.le).mpr ⟨(he x hx).1,hstep.1⟩
      refine ⟨hl, ?_⟩
      rw [f.evolve _ _ _ ht.le hs.le hl, pow_succ, ← mul_div_assoc, mul_one]
      exact hstep.2
  have hentry (ε : ℝ) (he : 0 < ε) : ∃ t : ℝ, 0 < t ∧ f.Enters 1 ε t := by
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one he (by norm_num : (1:ℝ) / 2 < 1)
    obtain ⟨t,ht,ht'⟩ := steps k
    have hk' := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num) (Nat.le_succ k)).trans_lt hk
    exact ⟨t,ht,fun x hx => ⟨(ht' x hx).1,(ht' x hx).2.trans hk'⟩⟩
  obtain ⟨hs,ha⟩ := f.stable_attraction_of_entries one_pos hentry
  apply (realizes_lip hf hz).gas.mpr
  apply h.las_iff_gas.mp
  exact (realizes_lip hf hz).las.mp ⟨hs,1,one_pos,fun x hx => ha x hx.le⟩

open Plane.Euler

/-- On homogeneous polynomial lists a single c.e. set of codes tests
both notions of attraction, at the same degree in every dimension n+2. -/
theorem Poly.homogeneous_attraction_upper (n d : ℕ) :
    ∃ S : ℕ → Prop, REPred S ∧ ∀ e, Poly.Domain n d e → Homogeneous d (Poly.field n e) →
      (S e ↔ ODE.LAS (Poly.field n e)) ∧ (S e ↔ ODE.GAS (Poly.field n e)) := by
  obtain ⟨p,hp⟩ := Pad.Power.routines (Poly.program n)
  let g := Pad.Power.grid n
  let S (e : ℕ) := ∃ m : ℕ, Entry g p e 1 1 1 (m + 1)
  have hs : REPred S := Index.project_enumerable
    (P := fun e m => Entry g p e 1 1 1 (m + 1))
    (entry_re g p .fst (.const 1) (.const 1) (.const 1) (Primrec.succ.comp .snd))
  refine ⟨S,hs,fun e he h => ?_⟩
  have hf : LocallyLipschitz (Poly.field n e) := (Poly.name n e).locallyLipschitz
  have hv : Valid g p e (Poly.field n e) := hp e _ _ (Poly.name n e)
  have ht : Traces (evolution_lip hf he.1) (Poly.field n e) :=
    fun _ _ _ hl => solves_lip hf hl
  have hg : S e ↔ ODE.GAS (Poly.field n e) := by
    rw [h.gas_iff_entry hf he.1]
    apply exists_congr
    intro m
    simpa [one_add_one_eq_two] using entry_spec ht hv 1 1 1 (m+1) one_pos
  exact ⟨hg.trans h.las_iff_gas.symm, hg⟩

theorem Poly.homogeneous_even {n d e : ℕ} (hd : Even d) (he : Poly.Domain n d e)
    (h : Homogeneous d (Poly.field n e)) :
    ¬ODE.LAS (Poly.field n e) ∧ ¬ODE.GAS (Poly.field n e) := by
  have hf : LocallyLipschitz (Poly.field n e) := (Poly.name n e).locallyLipschitz
  exact ⟨h.not_las_even hd hf he.1, h.not_gas_even hd hf he.1⟩

end Stability
