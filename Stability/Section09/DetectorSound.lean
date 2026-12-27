import Stability.Section09.DetectorTests

/-! # The soundness and rotation assertions of Lemma 9.2 -/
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

variable (I : Instance r v) (p : Fin (clockCount r v) → ℕ)

theorem nonnegative (y : Fin (dimension r v) → ℝ) :
    0 ≤ (data I p).h y (data I p).residual := by
  rw [residual I p 0 0]
  exact validityEnergyValue_nonneg _ _

theorem sound (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) : (data I p).Sound := by
  intro e j x hx hr hv μ hμ hm ht
  apply (I.unsolvable e j).mp
  apply (exists_prime_source_trajectory_iff_not_solvable p hp hinj
    _ (I.has_columns e (j+1)) μ hμ).mp
  refine ⟨x,(solves I p e j x).mp hx,hr,valid I p e (j+1) x hv,hm,fun q => ?_⟩
  simpa only [test I p e (j+1)] using ht q

open HGAS.Clocks.LockedControllerPhaseTrajectory

theorem clock (hp : ∀ i, (p i).Prime) :
    ∃ t i k, Nat.Prime t ∧ (data I p).Clock t i k := by
  let u : Fin (clockCount r v) := ⟨0,Nat.add_pos_left I.positive _⟩
  obtain ⟨i,k,h⟩ := coordinate u
  refine ⟨p u,i,k,hp u,?_⟩
  intro e j x hx hr hv
  obtain ⟨ω,z,hω,hz⟩ := phase p hp _ ((solves I p e j x).mp hx)
    hr (valid I p e (j+1) x hv) u
  have h₁ (t : ℝ) : x t i = (phasePath ω z t).c :=
    (h (x t)).1.trans (congrArg Controller.PhaseState.c (hz t))
  have h₂ (t : ℝ) : x t k = (phasePath ω z t).d :=
    (h (x t)).2.trans (congrArg Controller.PhaseState.d (hz t))
  refine ⟨ω,hω,fun t => ?_⟩
  simp only [h₁,h₂]
  refine ⟨?_,?_,phasePath_d_hasDerivAt _ _ _⟩
  · let y := PhaseClockFlow.phaseRotationFlow ω t z
    have ha := congrArg (fun a : ℝ => a^2) (Circle.norm_coe y)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at ha
    simpa only [phasePath, PhaseClockFlow.circlePhaseState,pow_two,one_mul] using! ha
  · simpa only [Controller.phaseField,neg_mul] using phasePath_c_hasDerivAt ω z t

end Stability.Reward.Detector

