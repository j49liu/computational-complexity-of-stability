import Stability.Section07.HomReward
import Stability.Section07.HomDecayLoss

/-! The phase inequality is pointwise in the initial direction. The
compactness argument turns it into a common estimate for all radii. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

theorem sphere_decay (hf : ContDiff ℝ 1 F) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ z, radius z = 1 → DampedPhase (fun t => drift F (direction F z t)) δ (2*π)) :
    ∃ C c : ℝ, 0 < c ∧ ∀ x : E, x ≠ 0 → ∃ y B, Orbit F (1/2) x y B ∧
      ∀ t : ℝ, 0 ≤ t → B t - B 0 ≤ C - c*t := by
  obtain ⟨C,c,_,hc,hu⟩ := uniform_gain_decay_on (φ := direction F) (B := reward F)
    unit_compact
    (fun x hx t _ => ((direction_orbit hf x).2 t).trans hx)
    (reward_cont hf).continuousOn (fun x _ s t _ _ => reward_add hf x s t)
    (fun x hx => (hp _ hx).loss (by positivity) hd (fun t _ => reward_deriv hf x t))
  refine ⟨C,c,hc,fun x hx => ?_⟩
  obtain ⟨y,B,hor,hf',_,hb⟩ := sphere_orbit hf hx
  refine ⟨y,B,hor,fun t ht => ?_⟩
  have he := hf'.unique (direction_orbit hf _).1 (tangent_smooth hf).locallyLipschitz
  have heq := two_sided (f := fun u => B u - reward F (Columns.unit x) u) (fun u => by
    simpa only [he,sub_self] using (hb u).fun_sub (reward_deriv hf (Columns.unit x) u)) t
  rw [show reward F _ 0 = 0 by simp [reward],sub_zero] at heq
  linarith [hu _ (normalized hx) t ht]

end Stability.Homogeneous

