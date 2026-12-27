import Stability.Section07.HomUnit

/-! The tangent extension is polynomial whenever the ambient field is.
On the sphere it subtracts the radial component. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

def drift (F : E → E) (x : E) := Radial.dot x (F x)
def tangent (F : E → E) (x : E) := radius x^2 • F x - drift F x • x

theorem drift_smooth (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (drift F) := by
  unfold drift Radial.dot coord
  fun_prop

theorem tangent_smooth (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (tangent F) := by
  have hs : ContDiff ℝ 1 (fun x : E => radius x^2) := by
    simp only [radius_sq,coord]
    fun_prop
  exact (hs.fun_smul hf).sub ((drift_smooth hf).fun_smul contDiff_id)

theorem tangent_dot (F : E → E) (x : E) : Radial.dot x (tangent F x) = 0 := by
  have he : Radial.dot x (tangent F x) =
      radius x^2 * drift F x - drift F x * radius x^2 := by
    rw [radius_sq]
    simp only [tangent,radius_sq,drift,Radial.dot,coord,map_sub,map_smul,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
  rw [he,mul_comm,sub_self]

theorem unit_lower (h : radius x = 1) : 1/2 ≤ ‖x‖ := by
  have hs := radius_sq_le x
  rw [h] at hs
  norm_num at hs
  nlinarith [norm_nonneg x]

theorem normalized (hx : x ≠ 0) : radius (Columns.unit x) = 1 := by
  have hr := radius_pos hx
  rw [Columns.unit,radius_smul,abs_of_pos (inv_pos.mpr hr),inv_mul_cancel₀ hr.ne']

open MeasureTheory intervalIntegral

theorem sphere_orbit (hf : ContDiff ℝ 1 F) (hx : x ≠ 0) :
    ∃ y B, Orbit F (1/2) x y B ∧ FullOrbit (tangent F) (Columns.unit x) y ∧
      (∀ t, radius (y t) = 1) ∧ ∀ t, HasDerivAt B (drift F (y t)) t := by
  obtain ⟨y,hy,hu⟩ := tangent_orbit (tangent_smooth hf).locallyLipschitz
    (by simp [tangent,radius_zero]) (tangent_dot _) (Columns.unit x)
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy.2 t).continuousAt
  have hb := (drift_smooth hf).continuous.comp hc
  let B (t : ℝ) := log (radius x) + ∫ s in (0:ℝ)..t, drift F (y s)
  have hd (t) : HasDerivAt B (drift F (y t)) t :=
    (integral_hasDerivAt_right (hb.intervalIntegrable _ _)
      (hb.stronglyMeasurableAtFilter _ _) hb.continuousAt).const_add _
  simp only [normalized hx] at hu
  refine ⟨y,B,⟨?_,fun t => unit_lower (hu t),fun t =>
    (norm_le_radius _).trans_eq (hu t),fun t => ⟨_,hd t,?_⟩⟩,hy,hu,hd⟩
  · simp [B,exp_log (radius_pos hx),hy.1,Columns.unit,smul_inv_smul₀ (radius_pos hx).ne']
  simpa [tangent,hu] using hy.2 t

end Stability.Homogeneous

