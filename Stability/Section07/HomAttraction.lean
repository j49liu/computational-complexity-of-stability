import Stability.Section07.HomDamped
import Stability.Section07.HomUniform
import Stability.Section07.HomDecayNorm

/-! On positive-speed chart paths it suffices to exclude infinitely
many forward hits. The angular and physical clocks are constructed
from the field, with no uniform cutoff assumed for the visits. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {δ : ℝ} {G : U → U} {Q : U → ℂ} {L : U → ℝ}

namespace Damped
variable (h : Damped F k δ G Q L)
include h

theorem gas (finite : ∀ γ : ℝ → U,
    (∀ t, HasDerivAt γ (L (γ t) • G (γ t)) t) → (∀ t : ℝ, 0 ≤ t → 0 < L (γ t)) →
    {t | 0 ≤ t ∧ Ray (Q (γ t))}.Finite) : ODE.GAS F := by
  apply gas_of_orbit_decay (by norm_num : 0 < (1/2:ℝ)) h.hom h.smooth.locallyLipschitz
  apply sphere_decay h.smooth h.positive
  intro z hz
  let y := direction F z
  have hy := (direction_orbit h.smooth z).1.2
  have hu (t) : radius (y t) = 1 := ((direction_orbit h.smooth z).2 t).trans hz
  by_cases hs : ∃ s, tangent F (y s) = 0
  · obtain ⟨s,hs⟩ := hs
    have he := stationary_orbit (tangent_smooth h.smooth).locallyLipschitz hy hs
    apply DampedPhase.stationary
    intro t _
    rw [he t]
    exact h.fixed (hu s) hs
  push Not at hs
  have hp := h.moving hy hu hs
  let γ := fun t => point (y t)
  have hd (t) : HasDerivAt γ (L (γ t) • G (γ t)) t := (hp t).2.2.1
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  exact DampedPhase.of_chart h.base h.mark (h.speed.comp hc) (fun t _ => (hp t).1)
    (fun t => (hp t).2.1) hd (fun t _ => (hp t).2.2.2)
    (fun t _ => h.orientation _) (finite γ hd)

end Damped

end Stability.Homogeneous

