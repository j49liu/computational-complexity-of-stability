import Stability.Section07.HomReduction
import Stability.Section07.HomAssembly
import Stability.Section07.ChartAssembly

/-! Theorem 7.3 from two geometric constructions. The first is
the countdown layout. The second is exactly the arrangement for
the general polynomial attraction reduction in Theorem 4.1. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Plane Radial Radial.Lift
variable {K : ℝ}

theorem homogeneous_attraction (h : Chart.Geometry K) :
    ∃ d₀ ≥ 3, ∀ n ≥ 2, ∀ d ≥ d₀, Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i)) := by
  obtain ⟨P,F,r,hr,hw,⟨c,hc,hT⟩,hs,ha⟩ := h.scheduled
  exact EscapeReduction.of_eventually (attraction_family P hr hw (padded_time F hc hT) hs ha)

theorem theorem_7_3 (h₁ : Geometry) (h₂ : Chart.Geometry K) :
    ∃ d₀ ≥ 3, ∀ n ≥ 2, ∀ d ≥ d₀,
      (AnnularReduction n d ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i))) ∧
      (Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i))) := by
  obtain ⟨a,ha⟩ := h₁.homogeneous_ls
  obtain ⟨b,hb,h⟩ := homogeneous_attraction h₂
  refine ⟨max a b,hb.trans (le_max_right ..),fun n hn d hd => ?_⟩
  exact ⟨ha n hn d ((le_max_left ..).trans hd),h n hn d ((le_max_right ..).trans hd)⟩


end Stability.Homogeneous

