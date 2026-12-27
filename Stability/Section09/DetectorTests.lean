import Stability.Section09.AffineTests
import Stability.Section09.DetectorPhase

/-! # Rational coefficient lists and fixed nonnegative residual -/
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

def row (e n : ℤ) (i : Fin (dimension r v)) : Tests.Row (dimension r v) :=
  PolynomialCode.decode (fieldCode (primeClockCodes p) (I.system e n) i)

def data : Tests.Data (dimension r v) (driftCount v) where
  base := row I p 0 0
  program := row I p 1 0 - row I p 0 0
  number := row I p 0 1 - row I p 0 0
  test := fun q => PolynomialCode.decode (driftCode I.base q)
  residual := validityIndex v

theorem solves (e j : ℕ) (x : ℝ → Fin (dimension r v) → ℝ) :
    (data I p).Solves e j x ↔
    IsIntegralCurve x (fun _ y => PolynomialFieldCode.realize
      (fieldCode (primeClockCodes p) (I.system e (j+1))) y) := by
  have heq : (data I p).field e (j+1) = velocity I (primeClockCodes p) e (j+1) := by
    funext y i
    rw [velocity_affine]
    simp only [Tests.Data.field,data,Pi.sub_apply,map_sub,Int.cast_add,Int.cast_natCast,
      Int.cast_one]
    rfl
  unfold Tests.Data.Solves
  rw [heq]
  rfl

theorem test (e n : ℤ) (y : Fin (dimension r v) → ℝ) (q : Fin (driftCount v)) :
    (data I p).h y q =
      MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) y (PolynomialCode.decode
        (driftCode (I.system e n) q)) := by
  rw [fixed_tests]
  rfl

theorem test_point (e n : ℤ) (z : State r v) (q : Fin (driftCount v)) :
    (data I p).h (point z) q = driftValue (I.system e n) z q :=
  (test I p e n _ _).trans (eval_driftCode _ _ _)

theorem residual (e n : ℤ) (y : Fin (dimension r v) → ℝ) :
    (data I p).h y (data I p).residual = validityEnergyValue (I.system e n) (state y) := by
  rw [test I p e n]
  simpa only [point_state] using! eval_driftCode_validityIndex (I.system e n) (state y)

theorem valid (e n : ℤ) (x : ℝ → Fin (dimension r v) → ℝ) (hv : (data I p).Valid x) :
    ∀ t, validityEnergyValue (I.system e n) (recoveredState x t) = 0 :=
  fun t => (residual I p e n (x t)).symm.trans (hv t)

end Stability.Reward.Detector
