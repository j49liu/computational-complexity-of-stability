import Stability.Section08.Base
import Stability.Section08.Rotate

/-! # First integrals of the base equations

Each rotation preserves its own radius. In the real coordinates,
the derivative of the sum of squares of the first k coordinates
cancels the derivative of the square of the last coordinate. -/
noncomputable section
namespace Stability.Uniform.Base.Orbit

variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ} {v : ℝ → Base k} (h : Orbit D P v)
include h

theorem z (t : ℝ) :
    HasDerivAt (fun s => (v s).1) (spin (v t).1) t :=
  (h t).fst

theorem y (i : Fin k) (t : ℝ) :
    HasDerivAt (fun s => (v s).2.1 i) (spin ((v t).2.1 i)) t :=
  hasDerivAt_pi.mp (h t).snd.fst i

theorem u (i : Fin k) (t : ℝ) :
    HasDerivAt (fun s => (v s).2.2.1 i)
      (B (v t) * (v t).2.2.2 * force D P (v t) i -
       (v t).2.2.1 i * (v t).2.2.2 * dot D P (v t)) t :=
  hasDerivAt_pi.mp (h t).snd.snd.fst i

theorem w (t : ℝ) :
    HasDerivAt (fun s => (v s).2.2.2) (-(v t).2.2.2^2 * dot D P (v t)) t :=
  (h t).snd.snd.snd

theorem alpha_eq (t : ℝ) : alpha (v t) = alpha (v 0) :=
  rotate_const (z := fun s => (v s).1) h.z t

theorem X_eq (t : ℝ) : X (v t) = X (v 0) :=
  funext fun i => rotate_const (z := fun s => (v s).2.1 i) (h.y i) t

theorem B_deriv (t : ℝ) : HasDerivAt (fun s => B (v s)) 0 t := by
  have hu := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h.u i t).fun_pow 2)
  apply (hu.fun_add ((h.w t).fun_pow 2)).congr_deriv
  norm_num
  have he :
      (∑ i, 2 * (v t).2.2.1 i * (B (v t) * (v t).2.2.2 * force D P (v t) i -
        (v t).2.2.1 i * (v t).2.2.2 * dot D P (v t))) =
      2 * B (v t) * (v t).2.2.2 * dot D P (v t) -
        2 * (v t).2.2.2 * dot D P (v t) * ∑ i, (v t).2.2.1 i ^ 2 := by
    conv_rhs =>
      lhs
      rw [dot, Finset.mul_sum]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he,B]
  ring

theorem B_eq (t : ℝ) : B (v t) = B (v 0) :=
  is_const_of_deriv_eq_zero (fun s => (h.B_deriv s).differentiableAt)
    (fun s => (h.B_deriv s).deriv) t 0

theorem energy_eq (t : ℝ) : energy (v t) = energy (v 0) := by
  rw [energy,h.alpha_eq t,h.X_eq t,h.B_eq t,energy]

end Stability.Uniform.Base.Orbit

