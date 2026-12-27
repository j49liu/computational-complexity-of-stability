import Stability.Section02.Tests

/-! # Analyticity of every field accepted by the Taylor decoder

We group the multi-indices by total degree. Each term gives a continuous
multilinear map with norm bounded by the norm of its coefficient.
Absolute convergence at the corner of each real box then gives infinite
radius of convergence for the resulting formal multilinear series. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power
open scoped NNReal ENNReal

variable {n e d : ℕ} {p : Program n} {F : Space n → Space n} {A : Multi n → Space n}

private def slots (k : Multi n) (h : degree k = d) :
    Fin d ≃ (Σ i, Fin (multiVec k i)) :=
  (Fintype.equivFinOfCardEq (by simpa [Fintype.card_sigma,degree_vec] using h)).symm

private def factor (k : Multi n) (h : degree k = d) (j : Fin d) : Space n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (slots k h j).1).comp (sep n).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def liftTerm (k : Multi n) (h : degree k = d) (v : Space n) :
    Space n [×d]→L[ℝ] Space n :=
  ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap
    (factor k h)).smulRight v

private theorem lift_apply (k : Multi n) (h : degree k = d) (v x : Space n) :
    liftTerm k h v (fun _ => x) = monomial x k • v := by
  change (∏ j, (sep n).symm x (slots k h j).1) • v = _
  rw [(slots k h).prod_comp (fun u => (sep n).symm x u.1),Fintype.prod_sigma,mono_vec]
  simp

private theorem lift_bound (k : Multi n) (h : degree k = d) (v : Space n) :
    ‖liftTerm k h v‖ ≤ ‖v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖(∏ j, (sep n).symm (x j) (slots k h j).1) • v‖ ≤ _
  rw [norm_smul,mul_comm,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  exact fun j _ => (norm_le_pi_norm _ _).trans_eq ((sep n).symm.norm_map _)

private theorem weighted (h : ExactName p e A F) (r : ℝ≥0) :
    Summable (fun k => ‖A k‖ * (r:ℝ)^(degree k)) := by
  have hs := (h.represents ((sep n) fun _ => r)).summable.norm
  apply hs.congr
  intro k
  rw [norm_smul,mono_vec,(sep n).symm_apply_apply,Finset.prod_pow_eq_pow_sum,
    ← degree_vec,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_comm]

private def piece (A : Multi n → Space n) (d : ℕ)
    (k : {k : Multi n // degree k = d}) : Space n [×d]→L[ℝ] Space n :=
  liftTerm k.val k.property (A k.val)

def series (A : Multi n → Space n) : FormalMultilinearSeries ℝ (Space n) (Space n) :=
  fun d => ∑' k, piece A d k

private instance finite_piece (n d : ℕ) : Finite {k : Multi n // degree k = d} := by
  let f : {k : Multi n // degree k = d} → Fin (cut n (d+1)) := fun k =>
    ⟨(enumerate n).symm k.val,by
      by_contra! he
      have h := cut_le n (d+1) _ he
      rw [Equiv.apply_symm_apply,k.property] at h
      omega⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext ((enumerate n).symm.injective (congrArg Fin.val h)))

private theorem series_summable (h : ExactName p e A F) (r : ℝ≥0) :
    Summable (fun d => ‖series A d‖ * (r:ℝ)^d) := by
  have ht := weighted h r
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (ht.hasSum.tsum_fiberwise degree).summable
  intro d
  have hs : Summable (fun k => ‖piece A d k‖) := Summable.of_finite
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hs) (by positivity)).trans ?_
  rw [← tsum_mul_right]
  refine (hs.mul_right _).tsum_le_tsum ?_ (ht.subtype (fun k => degree k = d))
  intro k
  change ‖piece A d k‖ * (r:ℝ)^d ≤ ‖A k.val‖ * (r:ℝ)^(degree k.val)
  rw [k.property]
  exact mul_le_mul_of_nonneg_right (lift_bound _ _ _) (by positivity)

theorem entire_series (h : ExactName p e A F) :
    HasFPowerSeriesOnBall F (series A) 0 ⊤ := by
  refine ⟨?_,by simp,?_⟩
  · apply ge_of_eq
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    exact (series A).le_radius_of_summable (series_summable h r)
  intro x _
  rw [zero_add]
  refine ((h.represents x).tsum_fiberwise degree).congr_fun ?_
  intro d
  have hp := ContinuousMultilinearMap.hasSum_eval (show Summable (piece A d) from Summable.of_finite).hasSum (fun _ => x)
  simpa only [series,piece,lift_apply] using! hp.tsum_eq.symm

theorem analytic_field (h : ExactName p e A F) : AnalyticOnNhd ℝ F Set.univ := by
  simpa using (entire_series h).analyticOnNhd


/-- Equality of all coefficients in one homogeneous degree already
forces equality of that derivative at the origin. -/
theorem derivatives_agree {e' : ℕ} {p' : Program n} {G : Space n → Space n}
    {B : Multi n → Space n} (h : ExactName p e A F) (h' : ExactName p' e' B G)
    (ha : ∀ a, degree a = d → A a = B a) :
    iteratedFDeriv ℝ d F 0 = iteratedFDeriv ℝ d G 0 := by
  have hs : series A d = series B d := by
    apply tsum_congr
    intro k
    rw [piece,piece,ha _ k.property]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [(entire_series h).iteratedFDeriv_eq_sum_of_completeSpace,
    (entire_series h').iteratedFDeriv_eq_sum_of_completeSpace,hs]

end Stability.Average
