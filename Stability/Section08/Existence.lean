import Stability.Section08.Base
import Stability.Section08.Rotate
import Stability.Section08.Projection

/-! # Global existence for the base equations in auxiliary time

The radii of the rotations and the initial projection energy determine
a continuous input to the projection equations. Conservation along the
constructed solution identifies this input with the autonomous force. -/

noncomputable section
namespace Stability.Uniform.Base

theorem orbit_exists {k : ℕ} {x : Base k} (D : ℕ) (P : MvPolynomial (Fin k) ℤ)
    (hs : energy x ≤ 1) : ∃ v, Orbit D P v ∧ v 0 = x := by
  obtain ⟨z, hz₀, hz⟩ := rotate_exists x.1
  choose y hy₀ hy using fun i => rotate_exists (x.2.1 i)
  let h (i : Fin k) (t : ℝ) :=
    (alpha x)^(2*D) * (((star (y i t))^2 / (1 - z t ^ 2 / 2)).re - B x) -
      16 * (homogeneousValue D P (alpha x) (X x))^2
  have hc (i : Fin k) : Continuous (h i) := by
    have ha : ‖z 0‖^2 ≤ 1 := by rw [hz₀]; exact (pieces x hs).1
    exact (continuous_const.mul ((rotate_continuous (hy i) hz ha).sub continuous_const)).sub
      continuous_const
  obtain ⟨u, w, hu₀, hw₀, hu⟩ := projection_exists h hc x.2.2.1 x.2.2.2
  let v (t : ℝ) : Base k := (z t, fun i => y i t, u t, w t)
  have ha (t) : alpha (v t) = alpha x := by
    change ‖z t‖^2 = ‖x.1‖^2
    rw [rotate_const hz t, hz₀]
  have hx (t) : X (v t) = X x := by
    funext i
    change ‖y i t‖^2 = ‖x.2.1 i‖^2
    rw [rotate_const (hy i) t, hy₀]
  have hb (t) : B (v t) = B x := (hu t).1
  have he (t i) : force D P (v t) i = h i t := by
    rw [force, ha, hx, hb]
    rfl
  refine ⟨v, fun t => ?_, Prod.ext hz₀ (Prod.ext (funext hy₀) (Prod.ext hu₀ hw₀))⟩
  have dy : HasDerivAt (fun s i => y i s) (fun i => spin (y i t)) t :=
    hasDerivAt_pi.mpr fun i => hy i t
  simp only [field, dot, he, hb]
  exact (hz t).prodMk (dy.prodMk ((hasDerivAt_pi.mpr (hu t).2.1).prodMk (hu t).2.2))

end Stability.Uniform.Base
