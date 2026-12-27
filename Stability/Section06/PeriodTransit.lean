import Stability.Section06.PeriodSection
import Stability.Section05.Calculus
import Stability.AppendixC.SlitTime

/-! # Passage in chart time through one tube

The fixed point on each transverse section gives the unique path of
the prescribed code. A positive longitudinal speed gives an actual
trajectory up to the far port with a uniform transit time bound. -/
noncomputable section
namespace Stability.Period.Section
open Metric Set Filter Topology
open scoped ContDiff

theorem passage_time {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Icc 0 1)) (hl : ∀ t ∈ Icc (0:ℝ) 1, b ≤ f t) :
    ∃ (τ : ℝ ≃o ℝ) (D : ℝ), τ 0 = 0 ∧ τ D = 1 ∧ 0 < D ∧ D ≤ 1/b ∧
      ∀ t ∈ Icc 0 D, τ t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt τ (f (τ t)) t := by
  have hm : MapsTo (fun t : ℝ => min t 1) (Ici 0) (Icc 0 1) :=
    fun t ht => ⟨le_min ht zero_le_one,min_le_right _ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  obtain ⟨τ,h₀,hd⟩ := Slit.time_change
    (hf.comp (continuous_id.min continuous_const).continuousOn hm)
    (fun t ht => hb.trans_le (hl _ (hm ht))) (M := M)
    (fun t ht => hM ⟨_,hm ht,rfl⟩)
  let D := τ.symm 1
  have h₁ : τ D = 1 := τ.apply_symm_apply 1
  have hD : 0 < D := τ.strictMono.lt_iff_lt.mp (by rw [h₀,h₁]; norm_num)
  have h (t) (ht : t ∈ Icc 0 D) : τ t ∈ Icc (0:ℝ) 1 ∧ HasDerivAt τ (f (τ t)) t := by
    have hh := (τ.monotone ht.2).trans_eq h₁
    exact ⟨⟨h₀.symm.trans_le (τ.monotone ht.1),hh⟩,by
      simpa only [Function.comp_apply,id_eq,min_eq_left hh] using hd t ht.1⟩
  refine ⟨τ,D,h₀,h₁,hD,?_,h⟩
  obtain ⟨x,hx,hf'⟩ := exists_hasDerivAt_eq_slope τ (f ∘ τ) hD τ.continuous.continuousOn
    (fun x hx => (h x (Ioo_subset_Icc_self hx)).2)
  rw [h₁,h₀,sub_zero,sub_zero] at hf'
  have hh := (hl _ (h x (Ioo_subset_Icc_self hx)).1).trans_eq hf'
  exact (le_div_iff₀ hb).mpr (by rw [mul_comm]; exact (le_div_iff₀ hD).mp hh)

variable {T : Set ℝ} {R : Set E} {e : ℝ × E → E} {r b : ℝ} {a : E}

/-- The vector field is given in tube coordinates. A true pair a
has a closed ball of radius r in the transverse rectangle. -/
theorem Control.passage (h : Control T R e r) (hi : Icc (0:ℝ) 1 ⊆ T)
    (ha : closedBall a r ⊆ R) {G : ℝ × E → ℝ × E}
    (hc : ContinuousOn G (T ×ˢ R)) (hb : 0 < b)
    (hs : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ R, b ≤ (G p).1)
    (hg : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ R,
      fderiv ℝ (fun z : ℝ × E => code e z.1 z.2) p (G p) = 0) :
    ∃ (X : ℝ → ℝ × E) (D : ℝ), 0 < D ∧ D ≤ 1/b ∧ (X 0).1 = 0 ∧ (X D).1 = 1 ∧
      ∀ t ∈ Icc 0 D, X t ∈ Icc (0:ℝ) 1 ×ˢ R ∧ dist (X t).2 a < r/2 ∧
        code e (X t).1 (X t).2 = a ∧ HasDerivAt X (G (X t)) t := by
  obtain ⟨v,hv⟩ := h.recover ha
  let Y := fun s => (s,v s)
  have hY : ContinuousOn Y (Icc (0:ℝ) 1) :=
    continuousOn_id.prodMk (fun t ht => (hv t (hi ht)).1.continuousAt.continuousWithinAt)
  have hm (s) (hs : s ∈ Icc (0:ℝ) 1) : Y s ∈ Icc (0:ℝ) 1 ×ˢ R :=
    ⟨hs,(hv s (hi hs)).2.1⟩
  have hf : ContinuousOn (fun s => (G (Y s)).1) (Icc (0:ℝ) 1) :=
    (hc.comp hY (fun s ht => ⟨hi ht,(hm s ht).2⟩)).fst
  obtain ⟨τ,D,h₀,h₁,hD,hb',hd⟩ := passage_time hb hf (fun t ht => hs _ (hm t ht))
  refine ⟨Y ∘ τ,D,hD,hb',h₀,h₁,fun t ht => ?_⟩
  obtain ⟨hu,hd⟩ := hd t ht
  have hp := hm _ hu
  have hw := hb.trans_le (hs _ hp)
  have ht' := hi hu
  have hY' : HasDerivAt Y ((G (Y (τ t))).1⁻¹ • G (Y (τ t))) (τ t) :=
    h.tangent (fun s h' => ⟨(hv s h').2.1,(hv s h').2.2.2.1⟩) ht' _ hw (hg _ hp)
  refine ⟨hp,(hv _ ht').2.2.1,(hv _ ht').2.2.2.1,?_⟩
  simpa only [smul_inv_smul₀ hw.ne',Function.comp_apply] using hY'.scomp t hd

/-- Every solution in the tube preserves the recovered pair, including
partial passages and paths whose signed speed changes direction. -/
theorem Control.conserved (h : Control T R e r)
    {G : ℝ × E → ℝ × E} {X : ℝ → ℝ × E} {d : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ∀ p ∈ T ×ˢ R, fderiv ℝ (fun z : ℝ × E => code e z.1 z.2) p (G p) = 0)
    (hx : ∀ t ∈ Icc u v, X t ∈ T ×ˢ R)
    (hd : ∀ t ∈ Icc u v, HasDerivAt X (d t • G (X t)) t) :
    code e (X u).1 (X u).2 = code e (X v).1 (X v).2 := by
  let f (p : ℝ × E) := code e p.1 p.2
  apply Angle.endpoints (f := f ∘ X) huv
  intro t ht
  have hp := hx t ht
  have hf : DifferentiableAt ℝ f (X t) :=
    differentiableAt_snd.add ((h.smooth _ hp.1 _ hp.2).differentiableAt one_ne_zero)
  have he : fderiv ℝ f (X t) (G (X t)) = 0 := hg _ hp
  simpa only [map_smul,he,smul_zero] using hf.hasFDerivAt.comp_hasDerivAt t (hd t ht)

/-- Two visits to the same longitudinal level during one signed
traversal have exactly the same transverse coordinates. -/
theorem Control.revisit (h : Control T R e r)
    {G : ℝ × E → ℝ × E} {X : ℝ → ℝ × E} {d : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v)
    (hg : ∀ p ∈ T ×ˢ R, fderiv ℝ (fun z : ℝ × E => code e z.1 z.2) p (G p) = 0)
    (hx : ∀ t ∈ Icc u v, X t ∈ T ×ˢ R)
    (hd : ∀ t ∈ Icc u v, HasDerivAt X (d t • G (X t)) t) (he : (X u).1 = (X v).1) :
    X u = X v := by
  have ha := hx u (left_mem_Icc.mpr huv)
  have hb := hx v (right_mem_Icc.mpr huv)
  have hc := h.conserved huv hg hx hd
  rw [he] at hc
  exact Prod.ext he (h.unique hb.1 ha.2 hb.2 hc)

end Stability.Period.Section
