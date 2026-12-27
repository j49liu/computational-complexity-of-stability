import Stability.Section08.TensorBasic

/-! # Bounds from the one-letter exchange equations -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

theorem abs_sum_bound (f : ι → ℝ) {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ Fintype.card ι * C := by
  refine (Finset.abs_sum_le_sum_abs f _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => |f i|) C (fun i _ => h i)

theorem prod_bound {x : V (Fin n)} (hx : sq x = 1) (v : Word n k) (s : Finset (Fin k)) :
    |∏ i ∈ s, x (v i)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => abs_le_unit hx.le (v i)

theorem telescope {x : V (Fin n)} {z : V (Word n k)} {δ : ℝ}
    (hx : sq x = 1) (hz : ∀ w j i,
      |x i * z w - x (w j) * z (Function.update w j i)| ≤ δ)
    (s : Finset (Fin k)) (w v : Word n k) (he : ∀ j ∉ s, w j = v j) :
    |z w * ∏ j ∈ s, x (v j) - z v * ∏ j ∈ s, x (w j)| ≤ s.card * δ := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    have : w = v := funext fun j => he j (by simp)
    simp [this]
  | @insert j s hj ih =>
    let w' := Function.update w j (v j)
    have he' : ∀ i ∉ s, w' i = v i := by
      intro i hi
      by_cases h : i = j
      · subst i; simp [w']
      · rw [show w' i = w i from Function.update_of_ne h _ _]
        exact he i (by simp [h,hi])
    have hprod : (∏ l ∈ s, x (w' l)) = ∏ l ∈ s, x (w l) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have h : l ≠ j := by rintro rfl; exact hj hl
      exact congrArg x (Function.update_of_ne h _ _)
    have h₁ := mul_le_mul (hz w j (v j)) (prod_bound hx v s)
      (abs_nonneg _) ((abs_nonneg _).trans (hz w j (v j)))
    have h₂ := mul_le_mul (abs_le_unit hx.le (w j)) (ih w' he') (abs_nonneg _) zero_le_one
    rw [← abs_mul,mul_one] at h₁
    rw [← abs_mul,one_mul,hprod] at h₂
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      Nat.cast_add,Nat.cast_one]
    convert (abs_add_le _ _).trans (add_le_add h₁ h₂) using 2
    · dsimp [w']
      ring
    · ring

def dot (x z : V ι) : ℝ := ∑ i, x i * z i

theorem dot_self (x : V ι) : dot x x = sq x := by simp [dot,sq,pow_two]

theorem project_bound {u z : V ι} {C : ℝ} (hu : sq u = 1)
    (h : ∀ i j, |z i * u j - z j * u i| ≤ C) (i : ι) :
    |z i - dot z u * u i| ≤ Fintype.card ι * C := by
  have he : z i - dot z u * u i = ∑ j, (z i * u j - z j * u i) * u j := by
    conv_lhs => lhs; rw [← mul_one (z i),← hu]
    simp only [sq,dot,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  apply abs_sum_bound
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le_unit hu.le j)).trans (h i j)

theorem dot_sq_bound {u z : V ι} {C : ℝ} (hz : sq z ≤ 1)
    (h : ∀ i, |z i - dot z u * u i| ≤ C) :
    |sq z - dot z u ^ 2| ≤ Fintype.card ι * C := by
  have he : sq z - dot z u ^ 2 = ∑ i, (z i - dot z u * u i) * z i := by
    rw [pow_two]
    conv_lhs => rhs; rhs; unfold dot
    simp only [sq,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [he]
  apply abs_sum_bound
  intro j
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le_unit hz j)).trans (h j)

end Stability.Uniform.Tensor
