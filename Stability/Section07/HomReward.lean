import Stability.Section07.HomTangent
import Stability.Section07.HomDecay

/-! Joint continuity and additivity of the logarithmic gain, in
the same four physical coordinates as the polynomial decoder. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

open intervalIntegral MeasureTheory

def direction (F : E → E) := LocalFlow.run (tangent F)
def reward (F : E → E) (x : E) (t : ℝ) := ∫ s in (0:ℝ)..t, drift F (direction F x s)

theorem unit_compact : IsCompact {x : E | radius x = 1} := by
  apply (isCompact_closedBall (0 : E) 1).of_isClosed_subset
    (isClosed_eq radius_cont continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_radius _).trans_eq hx

variable (hf : ContDiff ℝ 1 F)
include hf
theorem direction_orbit (x : E) :
    FullOrbit (tangent F) x (direction F x) ∧ ∀ t, radius (direction F x t) = radius x := by
  have ht := (tangent_smooth hf).locallyLipschitz
  obtain ⟨z,hz,hu⟩ := tangent_orbit ht (by simp [tangent,radius_zero]) (tangent_dot _) x
  have he : direction F x = z := by
    funext t
    exact (show LocalFlow.Arc (tangent F) x t z from ⟨hz.1,fun s _ => hz.2 s⟩).value ht
  rw [he]
  exact ⟨hz,hu⟩

theorem direction_cont : Continuous (Function.uncurry (direction F)) := by
  have ht := (tangent_smooth hf).locallyLipschitz
  have hz : tangent F 0 = 0 := by simp [tangent,radius_zero]
  apply continuousOn_univ.mp
  apply (LocalFlow.evolution_lip ht hz).continuous.mono
  rintro ⟨x,t⟩ _
  obtain ⟨h,_⟩ := direction_orbit hf x
  exact ⟨_,h.1,fun s _ => h.2 s⟩

theorem reward_cont : Continuous (Function.uncurry (reward F)) := by
  apply continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : E × ℝ => fun t => drift F (direction F p.1 t)) _ continuous_snd
  exact (drift_smooth hf).continuous.comp
    ((direction_cont hf).comp ((continuous_fst.fst).prodMk continuous_snd))

theorem reward_deriv (x : E) (t : ℝ) :
    HasDerivAt (reward F x) (drift F (direction F x t)) t := by
  have hc : Continuous (fun s => drift F (direction F x s)) :=
    (drift_smooth hf).continuous.comp ((direction_cont hf).comp (continuous_const.prodMk continuous_id))
  exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem reward_add (x : E) (s t : ℝ) :
    reward F x (s+t) = reward F x s + reward F (direction F x s) t := by
  have hv : FullOrbit (tangent F) (direction F x s) (fun u => direction F x (u+s)) :=
    ⟨by simp,fun u => ((direction_orbit hf x).1.2 (u+s)).comp_add_const u s⟩
  have he := hv.unique (direction_orbit hf _).1 (tangent_smooth hf).locallyLipschitz
  have hd := two_sided (f := fun u => reward F x (u+s) - reward F (direction F x s) u)
    (fun u => by
      have h := ((reward_deriv hf x (u+s)).comp_add_const u s).fun_sub
        (reward_deriv hf (direction F x s) u)
      simpa only [← he,sub_self] using h) t
  rw [zero_add,show reward F _ 0 = 0 by simp [reward],sub_zero] at hd
  rw [add_comm s t]
  linarith

end Stability.Homogeneous

