import Stability.Section09.DetectorAffine
import Stability.Section09.SLL.Stability.Selection.OrdinaryTimeSourceEquivalence

/-! # A fixed coordinate rotating at one of the two square roots of a prime -/
noncomputable section
namespace Stability.Reward.Detector
open HGAS HGAS.Clocks HGAS.FixedDetectorPolynomialCode
open HGAS.NormalizedCorrectedFixedDetectorDriftCode (driftCode driftCount validityIndex)
open Arithmetic
variable {r v : ℕ}
open HGAS.NormalizedCorrectedFixedDetectorDriftCode
  (validityEnergyValue validityEnergyValue_nonneg validityEnergyValue_eq_zero_iff
   eval_driftCode_validityIndex eval_driftCode driftValue)
open HGAS.Clocks.ObservedTimeChangedControllerPhaseHaar
open HGAS.FixedDetectorReverseTrajectoryCrosswalk
open Stability.Selection Filter Topology

open HGAS.Clocks.LockedControllerPhaseTrajectory

theorem coordinate (k : Fin (clockCount r v)) :
    ∃ i j : Fin (dimension r v), ∀ x : Fin (dimension r v) → ℝ,
      x i = ((state x).base.base.source.controllers k).phase.c ∧
      x j = ((state x).base.base.source.controllers k).phase.d := by
  exact ⟨_,_,fun _ => ⟨rfl,rfl⟩⟩

theorem phase (p : Fin (clockCount r v) → ℕ) (hp : ∀ i, (p i).Prime)
    (I : DQLSystem r v) {x : ℝ → Fin (dimension r v) → ℝ}
    (hx : IsIntegralCurve x (fun _ y => PolynomialFieldCode.realize
      (fieldCode (primeClockCodes p) I) y))
    (hr : ForwardRecurrentAt x 0)
    (hv : ∀ t, validityEnergyValue I (recoveredState x t) = 0)
    (k : Fin (clockCount r v)) :
    ∃ (ω : ℝ) (z : Circle), ω ^ 2 = p k ∧ ∀ t,
      ((state (x t)).base.base.source.controllers k).phase = phasePath ω z t := by
  let c := detectorClockPoint x
  let a := primeClockCodes p
  let u := LockedControllerPhaseCompleteCurve.initialController c
  have hs := isStructuredTrajectory_of_isIntegralCurve a I x hx
  have hu : u = detectorInitialController x := by
    funext i
    simp only [u,LockedControllerPhaseCompleteCurve.initialController,c,
      detectorClockPoint,detectorInitialController,
      HGAS.Modular.ControllerProductLinkedJacobiFamilyPolynomialCode.controllersPoint,
      ControllerPhaseProductPolynomialCode.state_point]
  have he : ∀ i, Controller.IsControllerEquilibrium (RationalCode.decode (a i) : ℝ) (u i) := by
    rw [hu]
    exact detector_initialController_equilibrium a (primeClockCodes_gt_one p hp) I hx hr hv
  have hc : Controller.controllerRadiusSq (u k) = 1 := by
    rw [hu]
    exact ((validityEnergyValue_eq_zero_iff I _).mp (hv 0)).2.1 _
  have hphase := fun i => (detectorClockPoint_onClockCircles I hv 0 i).2
  refine ⟨angularVelocity a u k,LockedControllerPhaseCompleteCurve.initialPhase c hphase k,?_,?_⟩
  · exact (Controller.lockedFrequency_sq_of_lock _ _
      ((Controller.isControllerEquilibrium_iff_lock_of_unit _ _ hc).mp (he k))).trans
        (decode_primeClockCodes p k)
  intro t
  have h := LockedControllerPhaseCompleteCurve.state_curve_eq_stateFamily
    a c hs.controllers hphase he t
  have h' := congrArg (fun z => (z k).phase) h
  simpa only [c,detectorClockPoint,
    HGAS.Modular.ControllerProductLinkedJacobiFamilyPolynomialCode.controllersPoint,
    ControllerPhaseProductPolynomialCode.state_point] using! h'

end Stability.Reward.Detector

