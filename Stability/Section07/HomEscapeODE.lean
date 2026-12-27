import Stability.Section07.HomEscapePhase
import Stability.Section07.HomDecayAngular
import Stability.Section08.Clock
import Stability.Section02.Homogeneous

/-! # A finite physical escape from a growing angular path

The integral clock has a finite limit L. Its inverse on [0,L)
tends to infinity at L, so the whole physical radius tends to
infinity there. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Stability.Uniform Real Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x : E} {B : ℝ → ℝ} {τ : ℕ → ℝ} {a T k α : ℝ}

/-- The curve solves the physical equation on the half-open interval.
No values at or beyond its finite endpoint are prescribed. -/
def Escapes (F : E → E) (x : E) :=
  ∃ L > (0:ℝ), ∃ γ : ℝ → E, γ 0 = x ∧
    (∀ t ∈ Ico 0 L, HasDerivAt γ (F (γ t)) t) ∧
    Tendsto (fun t => ‖γ t‖) (𝓝[<] L) atTop

private theorem finite_clock {c : ℝ → ℝ} {y : ℝ → E} {L : ℝ}
    (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (hl : 0 < L) (ht : Tendsto (clock c) atTop (𝓝 L))
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (c t • F (y t)) t)
    (hn : Tendsto (fun t => ‖y t‖) atTop atTop) :
    Escapes F (y 0) := by
  have hm := clock_mono hc hp
  let u := Function.invFun (clock c)
  have hu : Function.LeftInverse u (clock c) := Function.leftInverse_invFun hm.injective
  have hi {s : ℝ} (hs : s ∈ Ico 0 L) : ∃ t, 0 ≤ t ∧ clock c t = s := by
    obtain ⟨b,hb,hbs⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (ht.eventually (lt_mem_nhds hs.2))).exists
    have hcont : Continuous (clock c) :=
      continuous_iff_continuousAt.mpr fun t => (clock_deriv hc t).continuousAt
    obtain ⟨t,h',he⟩ := intermediate_value_Icc hb hcont.continuousOn
      (show s ∈ Icc (clock c 0) (clock c b) from ⟨by simpa using hs.1,le_of_lt hbs⟩)
    exact ⟨t,h'.1,he⟩
  have htop : Tendsto u (𝓝[<] L) atTop := by
    apply tendsto_atTop.mpr
    intro t
    have hlt : clock c t < L :=
      (hm (show t < t+1 by linarith)).trans_le
        (ge_of_tendsto ht ((eventually_ge_atTop _).mono fun _ hs => hm.monotone hs))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hl),
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hlt),self_mem_nhdsWithin]
      with s hs hts hs'
    obtain ⟨r,_,rfl⟩ := hi (show s ∈ Ico 0 L from ⟨le_of_lt hs,hs'⟩)
    rw [hu r]
    exact (hm.lt_iff_lt.mp hts).le
  refine ⟨L,hl,y ∘ u,congrArg y (by simpa using hu 0),?_,hn.comp htop⟩
  intro s hs
  obtain ⟨t,ht,rfl⟩ := hi hs
  have hd : HasStrictDerivAt (clock c) (c t) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall (clock_deriv hc)) hc.continuousAt
  have hv := (hd.to_local_left_inverse (hp t).ne' (Eventually.of_forall hu)).hasDerivAt
  rw [Function.comp_apply,hu t]
  simpa only [inv_smul_smul₀ (hp t).ne'] using
    (hy t ht).scomp_of_eq (clock c t) hv (hu t).symm

/-- A uniform positive lower bound on the norm of a direction suffices,
including for the maximum norm in a product chart. -/
theorem HitGrowth.escape (h : HitGrowth B τ a T) (hk : 0 < k) (hα : 0 < α)
    {K : ℝ} (hK : 0 < K) {y : ℝ → E} (hy : y 0 = x)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y ((α * exp (-k * B t)) • F (y t)) t)
    (hr : ∀ t, 0 ≤ t → K * exp (B t) ≤ ‖y t‖) : Escapes F x := by
  let c := fun t => α * exp (-k * B (max t 0))
  have hB : Continuous (fun t : ℝ => B (max t 0)) :=
    h.continuous.comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right t _))
  have hc : Continuous c := continuous_const.mul (continuous_const.mul hB).rexp
  obtain ⟨L,hL,_,ht,hn⟩ := h.physical hk
  have ht' : Tendsto (clock c) atTop (𝓝 (α*L)) := by
    apply (ht.const_mul α).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [clock,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    intro s hs
    simp only [c,max_eq_left hs.1]
  rw [← hy]
  apply finite_clock hc (fun _ => mul_pos hα (exp_pos _)) (mul_pos hα hL) ht'
  · intro t ht
    simpa only [c,max_eq_left ht] using hd t ht
  exact tendsto_atTop_mono' _ ((eventually_ge_atTop (0:ℝ)).mono hr) (hn.const_mul_atTop hK)

theorem AngularPath.escape (p : AngularPath F x B k) (h : HitGrowth B τ a T)
    (hk : 0 < k) (hx : x ≠ 0) : Escapes F x := by
  obtain ⟨α,y,hα,hy,hd⟩ := p
  exact h.escape hk hα (norm_pos_iff.mpr hx) hy
    (fun t ht => (hd t ht).2) (fun t ht => (hd t ht).1.ge)

/-- A Lipschitz field admits no global solution from the escaping
point. Uniqueness is only used on compact intervals below the limit. -/
theorem Escapes.no_global (h : Escapes F x) (hf : LocallyLipschitz F) :
    ¬ ∃ z, ODE.Solves F x z := by
  obtain ⟨L,hL,γ,h₀,hγ,hn⟩ := h
  rintro ⟨z,hz⟩
  have hc : ContinuousOn z (Icc 0 L) := hz.2.continuousOn.mono Icc_subset_Ici_self
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  have hpos : ∀ᶠ t in 𝓝[<] L, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hL)
  obtain ⟨t,ht,hlt,hm⟩ := (hpos.and ((show ∀ᶠ t in 𝓝[<] L, t < L from self_mem_nhdsWithin).and
    (hn.eventually (eventually_gt_atTop M)))).exists
  have hd (s) (hs : s ∈ Icc 0 t) := hγ s ⟨hs.1,hs.2.trans_lt hlt⟩
  have ha := HasDerivAt.continuousOn hd
  have hb : ContinuousOn z (Icc 0 t) := hc.mono (Icc_subset_Icc le_rfl hlt.le)
  let S := z '' Icc 0 t ∪ γ '' Icc 0 t
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hb).union
    (isCompact_Icc.image_of_continuousOn ha)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hf.locallyLipschitzOn
  have he : EqOn z γ (Icc 0 t) := ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => F) (s := fun _ => S) (K := K) (fun _ _ => hK)
    hb (fun r hr => (hz.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (fun r hr => Or.inl ⟨r,Ico_subset_Icc_self hr,rfl⟩)
    ha (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (fun r hr => Or.inr ⟨r,Ico_subset_Icc_self hr,rfl⟩) (hz.1.trans h₀.symm)
  rw [← he (right_mem_Icc.mpr ht.le)] at hm
  exact hm.not_ge (hM ⟨t,⟨ht.le,hlt.le⟩,rfl⟩)

section Dilation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {x : E} {d : ℕ}

/-- Scaling a hypothetical global trajectory back to the escaping
initial value gives a contradiction for every neighborhood of zero. -/
theorem Escapes.small (h : Escapes F x) (hf : LocallyLipschitz F) (hom : Homogeneous d F)
    {δ : ℝ} (hδ : 0 < δ) : ∃ u, ‖u‖ < δ ∧ ¬ ∃ z, ODE.Solves F u z := by
  let c := δ / (‖x‖+1)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg hc.le]
    have he : c * (‖x‖+1) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  rintro ⟨z,hz⟩
  have he := hom.dilate hz (inv_pos.mpr hc)
  rw [inv_smul_smul₀ hc.ne'] at he
  exact h.no_global hf ⟨_,he⟩

theorem Escapes.unstable (h : Escapes F x) (hf : LocallyLipschitz F) (hom : Homogeneous d F) :
    ¬ ODE.LS F ∧ ¬ ODE.LAS F ∧ ¬ ODE.GAS F := by
  have hn : ¬ODE.LS F := by
    intro hs
    obtain ⟨δ,hδ,hd⟩ := hs 1 zero_lt_one
    obtain ⟨u,hu,he⟩ := h.small hf hom hδ
    exact he (hd u hu).1
  exact ⟨hn,fun h => hn h.1,fun h => hn h.1⟩

end Dilation
end Stability.Homogeneous
