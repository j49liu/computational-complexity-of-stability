import Stability.Section08.Test

/-! # Polynomial approximation at a nearby integer grid point

Homogenization replaces the growing box of frequency ratios by one
fixed compact box. A Lipschitz bound on this compact set applies at
every scale, including when the polynomial has degree less than D. -/
noncomputable section
namespace Stability.Uniform
open MvPolynomial Metric

variable {k D : ℕ}

/-- The polynomial in the scale and the unscaled squared norms. -/
private def gridPolynomial (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (z : ℝ × (Fin k → ℝ)) : ℝ :=
  ∑ a ∈ P.support, (P.coeff a : ℝ) * z.1^(D - ∑ i ∈ a.support, a i) *
    ∏ i ∈ a.support, z.2 i ^ a i

private theorem gridPolynomial_smooth (D : ℕ) (P : MvPolynomial (Fin k) ℤ) :
    ContDiff ℝ 1 (gridPolynomial D P) := by
  unfold gridPolynomial
  fun_prop

private theorem gridPolynomial_scale (P : MvPolynomial (Fin k) ℤ) (hp : P.totalDegree ≤ D)
    (α : ℝ) (p : Fin k → ℝ) :
    gridPolynomial D P (α,α • p) = α^D * aeval p P := by
  rw [gridPolynomial,aeval_def,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hp
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,algebraMap_int_eq,Int.coe_castRingHom]
  rw [← mul_assoc, mul_assoc (P.coeff a : ℝ),← pow_add,Nat.sub_add_cancel he]
  ring

private theorem eval_grid (P : MvPolynomial (Fin k) ℤ) (m : Fin k → ℕ) :
    aeval (fun i => (m i : ℝ)) P = (eval (fun i => (m i : ℤ)) P : ℝ) := by
  rw [aeval_def,eval₂_eq,eval_eq]
  simp


theorem grid_approx (P : MvPolynomial (Fin k) ℤ) (hd : 1 ≤ D) (hp : P.totalDegree ≤ D) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ α : ℝ, 0 < α → α ≤ 1 →
    ∀ p : Fin k → ℝ, (∀ i, 0 ≤ p i) → (∀ i, α * p i ≤ 1) →
    ∀ m : Fin k → ℕ, (∀ i, |(m i : ℝ) - p i| < α^D / (4*K)) →
      |aeval p P - (eval (fun i => (m i : ℤ)) P : ℝ)| ≤ α/4 := by
  obtain ⟨L,hL⟩ := (gridPolynomial_smooth D P).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall (0 : ℝ × (Fin k → ℝ)) 2) (isCompact_closedBall _ _)
  let K := max 1 (L : ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := by linarith
  refine ⟨K,hK,fun α ha ha' p hpos hbox m hm => ?_⟩
  let q := fun i => (m i : ℝ)
  let δ := α^D / (4*K)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by
    have h := pow_le_of_le_one ha.le ha' (show D ≠ 0 by omega)
    exact (div_le_iff₀ (by positivity : 0 < 4*K)).mpr (by linarith)
  have hdiff : ‖p-q‖ ≤ δ := by
    rw [norm_sub_rev]
    exact (pi_norm_le_iff_of_nonneg hδ).mpr fun i => by
      simp only [Pi.sub_apply,Real.norm_eq_abs]
      exact (hm i).le
  have hnorm : ‖α • p‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.smul_apply,smul_eq_mul,Real.norm_of_nonneg (mul_nonneg ha.le (hpos i))]
    exact hbox i
  have hy : ‖(α,α • p)‖ ≤ 1 := by
    rw [Prod.norm_def,Real.norm_of_nonneg ha.le]
    exact max_le ha' hnorm
  have hdist : ‖(α,α • p) - (α,α • q)‖ ≤ α * δ := by
    rw [Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,← smul_sub,norm_smul,
      Real.norm_of_nonneg ha.le]
    exact max_le (mul_nonneg ha.le hδ) (mul_le_mul_of_nonneg_left hdiff ha.le)
  have hx : ‖(α,α • q)‖ ≤ 2 := by
    refine (norm_le_norm_sub_add _ (α,α • p)).trans ?_
    rw [norm_sub_rev]
    linarith [mul_le_of_le_one_left hδ ha']
  have hh := hL.norm_sub_le
    (show (α,α • p) ∈ closedBall 0 2 by simpa using hy.trans (by norm_num : (1:ℝ) ≤ 2))
    (show (α,α • q) ∈ closedBall 0 2 by simpa using hx)
  rw [gridPolynomial_scale P hp,gridPolynomial_scale P hp,← mul_sub,
    Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ha D)] at hh
  rw [← eval_grid]
  refine le_of_mul_le_mul_left (hh.trans ?_) (pow_pos ha D)
  calc
    _ ≤ K * (α * δ) := mul_le_mul (le_max_right _ _) hdist (norm_nonneg _) hK'.le
    _ = α^D * (α / 4) := by unfold δ; field_simp

end Stability.Uniform

