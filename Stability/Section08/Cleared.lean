import Stability.Section08.Force

/-! # One polynomial in the parameter and coordinates for each entry -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

variable {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

namespace Form

theorem scaled_u (h : Family D F Q) (i : Fin k) :
    Form (fun e x => speed x * read (tangent D (F e) x) (.u i)) := by
  have he (e : ℕ) (x : Direction k) :
      speed x * read (tangent D (F e) x) (.u i) =
        B x.1 * x.1.2.2.2 * (speed x * force D (F e) x.1 i) -
        x.1.2.2.1 i * x.1.2.2.2 * (speed x * dot D (F e) x.1) := by
    simp only [read,tangent,field]
    ring
  simp only [he]
  exact ((real_mass.mul last).mul (scaled_force h i)).sub
    (((proj i).mul last).mul (scaled_dot h))

theorem scaled_w (h : Family D F Q) :
    Form (fun e x => speed x * read (tangent D (F e) x) .w) := by
  simp only [read,tangent,field,mul_left_comm (speed _)]
  exact (last.pow 2).neg.mul (scaled_dot h)

theorem scaled_tangent (h : Family D F Q) (i : Coordinate k) :
    Form (fun e x => speed x * read (tangent D (F e) x) i) := by
  cases i with
  | zre => exact angular.mul CForm.z.spin_form.1
  | zim => exact angular.mul CForm.z.spin_form.2
  | yre i => exact angular.mul (CForm.y i).spin_form.1
  | yim i => exact angular.mul (CForm.y i).spin_form.2
  | u i => exact scaled_u h i
  | w => exact scaled_w h
  | ξ => exact angular.mul (((zsq.neg.mul (signal D)).mul first).mul (second.pow 2))
  | η => exact angular.mul (((zsq.mul (signal D)).mul second).mul (first.pow 2))

theorem components (h : Family D F Q) (j : Fin k) (i : Fin (3*k+3+2)) :
    Form (fun e x => frame k (cleared D (F e) j x) i) := by
  obtain ⟨c,rfl⟩ := (index k).surjective i
  simp only [cleared,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add (speed _)]
  simp only [frame_apply]
  exact (scaled_tangent h c).add (angular.mul ((radial D j).mul (coord c)))

end Form
end Direction
end Stability.Uniform
