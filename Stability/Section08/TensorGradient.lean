import Stability.Section08.TensorDerivative
import Stability.Section08.TensorNear

/-! # Normal derivative of the penalty near a lifted direction -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

def grad (y : State n k) : State n k := fun i => fderiv ℝ penalty y (Pi.single i 1)

theorem grad_dot (y h : State n k) : dot (grad y) h = fderiv ℝ penalty y h := by
  have hh := congrArg (fderiv ℝ penalty y) ((Pi.basisFun ℝ (Axis n k)).sum_repr h)
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,smul_eq_mul] at hh
  rw [dot_swap]
  exact hh

theorem grad_scale (a : ℝ) (y : State n k) : grad (a • y) = a^3 • grad y := by
  funext i
  simp only [grad,penalty_deriv,rel_scale,dr_scale,dot_scale,dot_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem on_sheet {p : State n k} (hp : p ∈ sheet n k) :
    sq p = 1 ∧ rel p = 0 ∧ penalty p = 0 ∧ grad p = 0 := by
  obtain ⟨σ,u,hσ,hu,rfl⟩ := hp
  refine ⟨lift_unit hσ hu,lift_rel hσ hu,?_,?_⟩
  · simp [penalty,lift_rel hσ hu,sq]
  funext i
  simp [grad,penalty_deriv,lift_rel hσ hu,dot]

theorem dot_cs (x z : V ι) : dot x z ^ 2 ≤ sq x * sq z :=
  Finset.sum_mul_sq_le_sq_mul_sq _ x z

theorem sq_norm (x : V ι) : sq x ≤ Fintype.card ι * ‖x‖^2 := by
  have h (i : ι) : x i ^ 2 ≤ ‖x‖^2 := by
    simpa using pow_le_pow_left₀ (norm_nonneg (x i)) (norm_le_pi_norm x i) 2
  simpa [sq] using Finset.sum_le_card_nsmul Finset.univ (fun i => x i ^ 2)
    (‖x‖^2) (fun i _ => h i)

theorem coord_mul (x : V ι) (i j : ι) : |x i * x j| ≤ sq x := by
  rw [abs_mul]
  exact (mul_le_mul (abs_le_root x i) (abs_le_root x j)
    (abs_nonneg _) (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (sq_nonneg' _))

theorem rel_bound (y : State n k) (i : Constraint n k) : |rel y i| ≤ 2 * sq y := by
  rcases i with _|⟨w,j,i⟩
  · rw [rel,sq_parts,abs_sub_le_iff]
    constructor <;> linarith [sq_nonneg' (core y),sq_nonneg' (block y)]
  · rw [rel,two_mul]
    exact (abs_sub _ _).trans (add_le_add (coord_mul y (.inl i) (.inr w))
      (coord_mul y (.inl (w j)) (.inr (Function.update w j i))))

def radiusConst (n k : ℕ) : ℝ :=
  (Fintype.card (Axis n k) + 1 : ℝ) * distanceConst n k ^ 2

theorem radius_pos : 0 < radiusConst n k := by
  unfold radiusConst
  have hh := distanceConst_pos (n := n) (k := k)
  positivity

theorem near_sq {y : State n k} (hy : sq y = 1) (hp : penalty y ≤ 1/4) :
    ∃ p ∈ sheet n k, sq (y-p) ≤ radiusConst n k * penalty y := by
  obtain ⟨p,hp,hn⟩ := near hy hp
  refine ⟨p,hp,(sq_norm _).trans ?_⟩
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,sq_sqrt (penalty_nonneg _)] at hh
  rw [radiusConst,mul_assoc]
  exact mul_le_mul (by linarith) hh (by positivity) (by positivity)

theorem lower_direction {y p : State n k} (hp : p ∈ sheet n k)
    (hh : sq (y-p) ≤ radiusConst n k * penalty y)
    (hs : 4 * (Fintype.card (Constraint n k) : ℝ) * radiusConst n k * √(penalty y) ≤ 1) :
    penalty y ≤ fderiv ℝ penalty y (y-p) := by
  have hrel : dr y (y-p) = rel y + rel (y-p) := by
    have ht := rel_difference y (y-p)
    rw [sub_sub_cancel,(on_sheet hp).2.1] at ht
    symm
    apply sub_eq_zero.mp
    rw [ht]
    abel
  have hs' : 2 * |dot (rel y) (rel (y-p))| ≤ penalty y := by
    have hdot : |dot (rel y) (rel (y-p))| ≤
        Fintype.card (Constraint n k) * (√(penalty y) * (2 * (radiusConst n k * penalty y))) := by
      apply abs_sum_bound
      intro i
      rw [abs_mul]
      exact mul_le_mul (abs_le_root _ i) ((rel_bound _ i).trans (by gcongr))
        (abs_nonneg _) (sqrt_nonneg _)
    apply (mul_le_mul_of_nonneg_left hdot (by norm_num : (0:ℝ) ≤ 2)).trans
    convert mul_le_mul_of_nonneg_right hs (penalty_nonneg y) using 1 <;> ring
  have ha (x z : V (Constraint n k)) : dot x (x+z) = sq x + dot x z := by
    rw [← dot_self]
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [penalty_deriv,hrel,ha]
  unfold penalty at *
  linarith [neg_le_abs (dot (rel y) (rel (y-p)))]

end Stability.Uniform.Tensor
