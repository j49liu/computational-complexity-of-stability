import Stability.Section09.DetectorSound

/-! # A bounded complete solution and a bounded primitive for each missing input -/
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

theorem witnesses (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ∃ (M : ℚ) (K : ℕ → ℕ) (L : ℕ), 1 ≤ M ∧ Primrec K ∧
      (∀ e, 1 ≤ K e) ∧ 1 ≤ L ∧ (data I p).Witnesses M K L := by
  obtain ⟨hM,_,hρ,hbound⟩ := detectorGraph_bounds_fixed_matrices I.base p hp hinj
  obtain ⟨K,L,hK,hL,hK₁,h⟩ := budget_exists I.base.rhs I.a I.b
    (detectorPrimitiveBudget I.base p (sourceRadiusIndex I.base) : ℝ)
    _ hρ (detectorDriftDegree I.base)
  refine ⟨_,K,L,hM,hK,hK₁,hL,?_⟩
  intro e j hj
  let J := I.system e (j+1)
  have hJ : ¬ J.Solvable := (I.unsolvable e j).mpr hj
  let u := fun i => ExplicitPositiveControllerEquilibrium.state (p i : ℝ)
  let ω := ScaledRadicalClock.scaledSignedPrimeSqrtFrequency (1/(2*Real.pi)) p (fun _ => 1)
  let τ := fun t => RadicalClock.torusTranslationFlow ω t 0
  let x := fun t => intendedSourceGraph J u (τ t)
  let A := fun t => detectorSourcePrimitive J p (τ t)
  refine ⟨x,A,(solves I p e j x).mpr (positivePrimeSourceGraph_isIntegralCurve J p hp 0),?_,?_⟩
  · intro t
    rw [residual I p e (j+1)]
    unfold x intendedSourceGraph
    rw [state_point]
    exact intendedSourceStateGraph_validityEnergy_zero J u
      (fun _ => ExplicitPositiveControllerEquilibrium.state_radiusSq _) _
  intro t
  have hb := (hbound J.rhs).2.2.1 (τ t)
  refine ⟨hb.1,hb.2.trans ?_,hasDerivAt_pi.mpr (fun i => ?_)⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using! h e (j+1)
  · change HasDerivAt _ ((data I p).h (point (intendedSourceStateGraph J u (τ t))) i) t
    rw [test_point I p e (j+1)]
    exact detectorSourcePrimitive_hasDerivAt_of_not_solvable J hJ p hp hinj 0 t i

theorem specification (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (data I p).Specification :=
  ⟨nonnegative I p, sound I p hp hinj, witnesses I p hp hinj, clock I p hp⟩

/-- Lemma 9.2. All lists are fixed. One nonnegative test combines the residuals
and the rotation conclusion holds on all forward recurrent trajectories. -/
theorem affine_tests : ∃ N H, ∃ D : Tests.Data N H, D.Specification := by
  obtain ⟨r,v,⟨I⟩⟩ := instance_exists
  let p : Fin (clockCount r v) → ℕ := fun i => Nat.nth Nat.Prime i.val
  exact ⟨_,_,data I p, specification I p (fun i => Nat.prime_nth_prime _)
    ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp Fin.val_injective)⟩

end Stability.Reward.Detector
