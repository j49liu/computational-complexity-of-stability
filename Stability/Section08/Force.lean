import Stability.Section08.Form
import Stability.Section08.Parameter

/-! # The cleared forcing terms have rational polynomial coordinates -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

variable {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

structure Family (D : ℕ) (F : ℕ → MvPolynomial (Fin k) ℤ)
    (Q : MvPolynomial (Option (Fin k)) ℤ) : Prop where
  fixed : Q.totalDegree < D
  degree : ∀ e, (F e).totalDegree < D
  value : ∀ (e : ℕ) (x : Fin k → ℝ),
    MvPolynomial.aeval (fun i => Option.elim i (e : ℝ) x) Q = MvPolynomial.aeval x (F e)


namespace Form

theorem zsq : Form (k := k) (fun _ x => alpha x.1) := CForm.z.norm
theorem ysq (i : Fin k) : Form (fun _ x => X x.1 i) := (CForm.y i).norm
theorem proj (i : Fin k) : Form (fun _ x => x.1.2.2.1 i) := coord (.u i)
theorem last : Form (k := k) (fun _ x => x.1.2.2.2) := coord .w
theorem first : Form (k := k) (fun _ x => x.2.1) := coord .ξ
theorem second : Form (k := k) (fun _ x => x.2.2) := coord .η

theorem real_mass : Form (k := k) (fun _ x => B x.1) :=
  (sum (s := Finset.univ) (fun i : Fin k => (proj i).pow 2)).add (last.pow 2)

theorem signal (D : ℕ) : Form (k := k) (fun _ x => output D x.1) :=
  ((zsq.pow (2*D)).mul real_mass).mul (last.pow 2)

theorem angular : Form (k := k) (fun _ x => speed x) := CForm.z.denom.norm

theorem observation (i : Fin k) : Form (fun _ x => speed x * input x.1 i) := by
  simp only [speed,input,rotate_clear]
  exact (((CForm.y i).conj.sq).mul CForm.z.conj.denom).1

theorem radial (D : ℕ) (j : Fin k) : Form (fun _ x => rate D j x) :=
  (((ysq j).mul (signal D)).mul (first.pow 2)).mul (second.pow 2)

theorem substitution (h : Family D F Q) :
    Form (fun e (x : Direction k) => homogeneousValue D (F e) (alpha x.1) (X x.1)) := by
  have hid (e : ℕ) (x : Direction k) :=
    extended_eq h.fixed (h.degree e) (h.value e) (alpha_nonneg x.1) (X x.1)
  simp only [← hid, extended]
  have term (i : Option (Fin k)) :
      Form (fun e (x : Direction k) => Option.elim i (e * alpha x.1) (X x.1)) := by
    cases i with
    | none => exact parameter.mul zsq
    | some i => exact ysq i
  exact sum (s := Q.support) fun l =>
    ((integer (Q.coeff l)).mul (prod (s := l.support) (fun i => (term i).pow (l i)))).mul
      (zsq.pow (D - ∑ i ∈ l.support, l i))

theorem scaled_force (h : Family D F Q) (i : Fin k) :
    Form (fun e (x : Direction k) => speed x * force D (F e) x.1 i) := by
  have he (e : ℕ) (x : Direction k) :
      speed x * force D (F e) x.1 i =
        alpha x.1^(2*D) * (speed x * input x.1 i - speed x * B x.1) -
        speed x * 16 * homogeneousValue D (F e) (alpha x.1) (X x.1)^2 := by
    unfold force
    ring
  simp only [he]
  exact ((zsq.pow (2*D)).mul ((observation i).sub (angular.mul real_mass))).sub
    ((angular.mul sixteen).mul ((substitution h).pow 2))

theorem scaled_dot (h : Family D F Q) :
    Form (fun e (x : Direction k) => speed x * dot D (F e) x.1) := by
  simp only [dot,Finset.mul_sum,mul_left_comm (speed _)]
  exact sum (s := Finset.univ) fun i => (proj i).mul (scaled_force h i)

end Form
end Direction
end Stability.Uniform
