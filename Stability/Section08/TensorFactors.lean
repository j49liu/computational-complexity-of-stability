import Stability.Section08.TensorVelocity

/-! # An odd sum-of-squares representation of the reward -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

theorem sq_outer (x : V ι) (y : V J) :
    sq (fun p : ι × J => x p.1 * y p.2) = sq x * sq y := by
  simp only [sq,Fintype.sum_prod_type,mul_pow,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

namespace BaseFlow
open Direction Base
variable {D : ℕ} {P : MvPolynomial (Fin k) ℤ} {q : ℝ → Direction k} {j : Fin k}
  {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

abbrev Index (k : ℕ) := Bool × Bool × Option (Fin k)

def part (z : ℂ) : Bool → ℝ
  | true => z.re
  | false => z.im

def piece (x : Direction k) : Option (Fin k) → ℝ
  | none => x.1.2.2.2
  | some i => x.1.2.2.1 i

def scalar (D : ℕ) (x : Direction k) := alpha x.1 ^ D * x.1.2.2.2 * x.2.1 * x.2.2

def root (D : ℕ) (j : Fin k) (x : Direction k) : V (Index k) :=
  scalar D x • fun p => part (1 - x.1.1^2/2) p.1 *
    (part (x.1.2.1 j) p.2.1 * piece x p.2.2)

theorem sq_part (z : ℂ) : sq (part z) = ‖z‖^2 := by
  rw [sq,Fintype.sum_bool,Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]
  rfl

theorem sq_piece (x : Direction k) : sq (piece x) = B x.1 := by
  rw [sq,Fintype.sum_option]
  exact add_comm _ _

theorem sq_root (D : ℕ) (j : Fin k) (x : Direction k) :
    sq (root D j x) = speed x * rate D j x := by
  rw [root,sq_scale,sq_outer (part (1 - x.1.1^2/2))
    (fun p : Bool × Option (Fin k) => part (x.1.2.1 j) p.1 * piece x p.2),
    sq_outer (part (x.1.2.1 j)) (piece x),sq_part,sq_part,sq_piece]
  unfold scalar speed rate X output
  rw [mul_comm 2 D,pow_mul]
  ring

theorem root_odd (D : ℕ) (j : Fin k) (x : Direction k) :
    root D j (-x) = -root D j x := by
  have hp (b : Bool) (z : ℂ) : part (-z) b = -part z b := by cases b <;> rfl
  have hu (i : Option (Fin k)) : piece (-x) i = -piece x i := by cases i <;> rfl
  funext p
  simp [root,scalar,alpha,hp,hu]

theorem part_form {g : ℕ → Direction k → ℂ} (h : CForm g) (b : Bool) :
    Form (fun e x => part (g e x) b) := by
  cases b
  · exact h.2
  · exact h.1

theorem piece_form (i : Option (Fin k)) : Form (fun _ (x : Direction k) => piece x i) := by
  cases i with
  | none => exact Form.last
  | some i => exact Form.proj i

theorem root_form (D : ℕ) (j : Fin k) (p : Index k) :
    Form (fun _ x => root D j x p) := by
  have h : Form (fun _ (x : Direction k) => scalar D x) :=
    (((Form.zsq.pow D).mul Form.last).mul Form.first).mul Form.second
  exact h.mul ((part_form CForm.z.denom p.1).mul
    ((part_form (CForm.y j) p.2.1).mul (piece_form p.2.2)))

end BaseFlow

end Stability.Uniform.Tensor
