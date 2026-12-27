import Stability.Section06.PeriodChartConnectors
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Smooth approximation on the parameter square and its seams

Clamping the coordinates extends a continuous map on a closed box to a
uniformly continuous map on the whole space. On a seam we add an affine
correction to retain the two prescribed endpoint values. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Set
open Pull (Sq)

private def clampI (x : ℝ) : ℝ := (projIcc 0 1 zero_le_one x).val

private theorem clampI_uniform : UniformContinuous clampI :=
  uniformContinuous_subtype_val.comp (LipschitzWith.projIcc _).uniformContinuous

private theorem clampI_mem (x : ℝ) : clampI x ∈ Picard.I :=
  (projIcc 0 1 zero_le_one x).property

private theorem clampI_eq {x : ℝ} (hx : x ∈ Picard.I) : clampI x = x := by
  rw [clampI,projIcc_of_mem _ hx]

private theorem box_approx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : E → Z} {δ : ℝ}
    (hK : IsCompact K) (h : ContinuousOn F K) (hd : 0 < δ)
    {c : E → E} (hc : UniformContinuous c) (hm : ∀ z, c z ∈ K) (he : ∀ z ∈ K, c z = z) :
    ∃ g : E → Z, ContDiff ℝ 2 g ∧ ∀ z ∈ K, dist (g z) (F z) ≤ δ := by
  have hu : UniformContinuous (F ∘ c) := uniformContinuousOn_univ.mp
    ((hK.uniformContinuousOn_of_continuous h).comp hc.uniformContinuousOn (fun _ _ => hm _))
  obtain ⟨g,hg,ha⟩ := hu.exists_contDiff_dist_le hd
  refine ⟨g,hg.of_le (by simp),fun z hz => ?_⟩
  simpa only [Function.comp_apply,he z hz] using (ha z).le

theorem square_approx {F : Sq → Z} (h : ContinuousOn F (Picard.I ×ˢ Picard.I))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : Sq → Z, ContDiff ℝ 2 g ∧
      ∀ z ∈ Picard.I ×ˢ Picard.I, dist (g z) (F z) ≤ δ :=
  box_approx (isCompact_Icc.prod isCompact_Icc) h hd (clampI_uniform.prodMap clampI_uniform)
    (fun z => ⟨clampI_mem z.1,clampI_mem z.2⟩)
    (fun _ hz => Prod.ext (clampI_eq hz.1) (clampI_eq hz.2))

theorem seam_approx {p : ℝ → Z} (h : ContinuousOn p Picard.I)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ g : ℝ → Z, ContDiff ℝ 2 g ∧ g 0 = p 0 ∧ g 1 = p 1 ∧
      ∀ t ∈ Picard.I, dist (g t) (p t) ≤ δ := by
  obtain ⟨f,hf,ha⟩ := box_approx isCompact_Icc h (by positivity : 0 < δ/4)
    clampI_uniform clampI_mem (fun _ ht => clampI_eq ht)
  let a := p 0 - f 0
  let b := p 1 - f 1
  refine ⟨fun t => f t + (1-t) • a + t • b,by fun_prop,?_,?_,?_⟩
  · simp [a]
  · simp [b]
  intro t ht
  have hs (u : ℝ) (hu : u ∈ Picard.I) (r : ℝ) (hr : r ∈ Picard.I) :
      ‖r • (p u - f u)‖ ≤ δ/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1,← dist_eq_norm,dist_comm]
    exact (mul_le_of_le_one_left dist_nonneg hr.2).trans (ha u hu)
  have hl : ‖(1-t) • a‖ ≤ δ/4 :=
    hs 0 (left_mem_Icc.mpr zero_le_one) _ ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hr : ‖t • b‖ ≤ δ/4 := hs 1 (right_mem_Icc.mpr zero_le_one) _ ht
  have ht' := ha t ht
  rw [dist_eq_norm] at ht' ⊢
  rw [show f t + (1-t) • a + t • b - p t = (f t - p t) + (1-t) • a + t • b by abel]
  exact (norm_add_le_of_le (norm_add_le_of_le ht' hl) hr).trans (by linarith)

end Stability.Period.Routing.Chart
