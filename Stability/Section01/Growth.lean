import Stability.Section01.PowerPadding

/-!
# Euclidean growth and forward images under padding

The identity for squared radii avoids changing the constant K by a
dimension-dependent norm comparison.
-/

noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power

variable {n m : ℕ} {F : Space n → Space n} {K : ℝ}

theorem rad_nonneg {n : ℕ} (x : Space n) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem growth {x y : Space (n+1)} (hK : 1 ≤ K)
    (ha : radius (Padding.split n y).1 ≤ K * radius (Padding.split n x).1)
    (hb : |y.2 0| ≤ |x.2 0|) : radius y ≤ K * radius x := by
  have h : radius y ^ 2 ≤ (K * radius x)^2 := by
    rw [mul_pow,radius_split,radius_split,mul_add]
    apply add_le_add
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (rad_nonneg _) ha _
    · have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs,sq_abs] at h
      exact h.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hK))
  exact le_of_sq_le_sq h (mul_nonneg (by linarith) (rad_nonneg _))

theorem smaller (x : Space (n+1)) :
    radius (Padding.split n x).1 ≤ radius x ∧ |x.2 0| ≤ radius x := by
  constructor
  · apply le_of_sq_le_sq _ (rad_nonneg _)
    rw [radius_split]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (rad_nonneg _)
    rw [sq_abs,radius_split]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem uniform_bound {x y : Space (n+1)} {R B : ℝ} (hx : radius x ≤ R)
    (ha : radius (Padding.split n y).1 ≤ B) (hb : |y.2 0| ≤ |x.2 0|) :
    radius y ≤ Real.sqrt (B^2 + R^2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [radius_split,Real.sq_sqrt (by positivity)]
  apply add_le_add (pow_le_pow_left₀ (rad_nonneg _) ha 2)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans ((smaller x).2.trans hx)) 2

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {L : E ≃L[ℝ] G}
  {A : E → E} {B : G → G}

theorem change_coordinates {x : E} {γ : ℝ → E} (h : ∀ y, L (A y) = B (L y))
    (hg : ODE.Solves A x γ) : ODE.Solves B (L x) (L ∘ γ) := by
  refine ⟨by simp [hg.1],fun t ht => ?_⟩
  simp only [Function.comp_apply,← h]
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hg.2 t ht)

theorem pull_solution {x : E} {γ : ℝ → G} (h : ∀ y, L (A y) = B (L y))
    (hg : ODE.Solves B (L x) γ) : ODE.Solves A x (L.symm ∘ γ) := by
  have hh (y : G) : L.symm (B y) = A (L.symm y) := by
    apply L.injective
    rw [L.apply_symm_apply,h,L.apply_symm_apply]
  simpa only [L.symm_apply_apply] using change_coordinates hh hg

end
end Stability.PowerPadding
