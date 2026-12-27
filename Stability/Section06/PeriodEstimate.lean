import Stability.Section06.PeriodCutoff

/-! Uniform approximation of a convolution kernel controls both
components of the jet. The support of the right factor bounds the part
of the kernel that is needed. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution Pointwise
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}
variable {μ : Measure (Point ι)} [μ.IsAddHaarMeasure] [IsNegInvariant μ]

theorem kernel_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ ψ : Point ι → ℝ} {f : Point ι → E} (hφ : Continuous φ) (hψ : Continuous ψ)
    (hf : Continuous f) (hs : HasCompactSupport f) {δ : ℝ}
    (h : ∀ z ∈ K - tsupport f, |φ z - ψ z| < δ) {x : Point ι} (hx : x ∈ K) :
    dist ((φ ⋆[lsmul ℝ ℝ, μ] f) x) ((ψ ⋆[lsmul ℝ ℝ, μ] f) x) ≤
      δ * ∫ y, ‖f y‖ ∂μ := by
  have hi {u : Point ι → ℝ} (hu : Continuous u) :
      Integrable (fun y => u (x-y) • f y) μ := by
    exact ((hu.comp (continuous_const.sub continuous_id)).smul hf).integrable_of_hasCompactSupport
      (hs.smul_left (f := fun y => u (x-y)))
  rw [dist_eq_norm,convolution_lsmul_swap,convolution_lsmul_swap,
    ← integral_sub (hi hφ) (hi hψ),← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hf.integrable_of_hasCompactSupport hs).norm.const_mul δ)
  refine Filter.Eventually.of_forall fun y => ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  by_cases hy : f y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_right
    (h _ (sub_mem_sub hx (subset_closure (show y ∈ Function.support f from hy)))).le
    (norm_nonneg _)

omit [IsNegInvariant μ] in
theorem convolution_deriv {φ f : Point ι → ℝ} (hφ : Continuous φ)
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (x : Point ι) :
    fderiv ℝ (φ ⋆[lsmul ℝ ℝ, μ] f) x =
      (φ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have hh := hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ (E := ℝ))
    (hφ.locallyIntegrable (μ := μ)) hf x
  exact hh.fderiv

theorem perturb_kernel (μ : Measure (Point ι)) [μ.IsAddHaarMeasure] [IsNegInvariant μ]
    {f : Point ι → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ φ ψ : Point ι → ℝ, Continuous φ → Continuous ψ →
      (∀ z ∈ K - tsupport f, |φ z - ψ z| < δ) →
      Close K ε (φ ⋆[lsmul ℝ ℝ, μ] f) (ψ ⋆[lsmul ℝ ℝ, μ] f) := by
  let A := ∫ y, ‖f y‖ ∂μ
  let B := ∫ y, ‖fderiv ℝ f y‖ ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => norm_nonneg _
  let δ := ε / (1+A+B)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ * (1+A+B) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hδ,fun φ ψ hφ hψ h x hx => ?_⟩
  rw [jet,jet,Prod.dist_eq,max_lt_iff,convolution_deriv hφ hf hs,convolution_deriv hψ hf hs]
  refine ⟨(kernel_dist hφ hψ hf.continuous hs h hx).trans_lt ?_,
    (kernel_dist (δ := δ) hφ hψ (hf.continuous_fderiv one_ne_zero) (hs.fderiv ℝ) ?_ hx).trans_lt ?_⟩
  · change δ*A < ε
    nlinarith
  · rintro _ ⟨z,hz,y,hy,rfl⟩
    exact h _ (sub_mem_sub hz ((tsupport_fderiv_subset ℝ) hy))
  change δ*B < ε
  nlinarith

end Stability.Period.Routing
