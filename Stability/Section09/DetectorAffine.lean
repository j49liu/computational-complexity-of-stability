import Stability.Section09.AffineWeight
import Stability.Section09.SLL.Stability.Selection.OrdinaryTimeDetectorBounds

/-! # The input parameters occur only in one oscillator -/
noncomputable section
namespace Stability.Reward.Detector
open HGAS HGAS.Clocks HGAS.FixedDetectorPolynomialCode
open HGAS.NormalizedCorrectedFixedDetectorDriftCode (driftCode driftCount validityIndex)
open Arithmetic
variable {r v : ℕ}

variable (I : Instance r v) (p : Fin (clockCount r v) → RationalCode)

theorem fixed_tests (e n : ℤ) :
    driftCode (I.system e n) = driftCode I.base := by rfl

theorem fixed_base (e n : ℤ) (x : DetectorPoissonReciprocalCode.State r v) :
    DetectorPoissonReciprocalCode.vectorField p (I.system e n) x =
      DetectorPoissonReciprocalCode.vectorField p I.base x := by rfl

def rate (e n : ℤ) (x : DetectorPoissonReciprocalCode.State r v) :=
  RHSOscillatorPolynomialCode.weightedFrequency (rhsWeightCode (I.system e n))
    (equationFrequencyCode p) (DetectorPoissonReciprocalCode.point x)

theorem rate_affine (e n : ℤ) (x : DetectorPoissonReciprocalCode.State r v) :
    rate I p e n x = rate I p 0 0 x + e * (rate I p 1 0 x - rate I p 0 0 x) +
                      n * (rate I p 0 1 x - rate I p 0 0 x) := by
  simp only [rate,weightedFrequency_eq,← Finset.sum_sub_distrib,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Instance.system,vary]
  push_cast
  ring

def velocity (e n : ℤ) (x : Fin (dimension r v) → ℝ) :=
  PolynomialFieldCode.realize (fieldCode p (I.system e n)) x

theorem velocity_affine (e n : ℤ) (x : Fin (dimension r v) → ℝ)
    (i : Fin (dimension r v)) :
    velocity I p e n x i = velocity I p 0 0 x i +
      e * (velocity I p 1 0 x i - velocity I p 0 0 x i) +
      n * (velocity I p 0 1 x i - velocity I p 0 0 x i) := by
  let y : State r v := state x
  let z := DetectorPoissonReciprocalCode.point
    (DetectorPoissonReciprocalCode.vectorField p I.base y.base)
  have vel (a b : ℤ) : velocity I p a b x =
      RHSOscillatorPolynomialCode.combinedPoint z
      (Controller.phaseField (-4 * rate I p a b y.base) y.rhs) := by
    unfold velocity
    rw [realize_fieldCode_arbitrary]
    rfl
  simp only [vel]
  rw [rate_affine I p e n]
  obtain ⟨i | i,rfl⟩ := (finSumFinEquiv (m := baseDimension r v) (n := 2)).surjective i
  · simp only [RHSOscillatorPolynomialCode.combinedPoint,PolynomialBlockCode.point,
      Equiv.symm_apply_apply]
    ring
  · fin_cases i <;>
      simp [RHSOscillatorPolynomialCode.combinedPoint,PolynomialBlockCode.point,
        Controller.phaseField] <;> ring

end Stability.Reward.Detector
