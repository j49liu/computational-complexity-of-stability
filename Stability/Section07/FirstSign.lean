import Stability.Section07.Switch

/-! Along every chart orbit the first gate satisfies a scalar linear
equation. Its sign is preserved even during a reversal at the second
gate. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)

def outer (t : ℝ) := O.c t * I.den J a (O.v t) (O.s t) * I.second a (O.v t) (O.s t)
def speed (t : ℝ) := I.outer O t * I.first a (O.v t)

theorem outer_cont : ContinuousOn (I.outer O) (Ici 0) :=
  (O.clock.mul (I.denominator O J)).mul (I.second_cont O)

variable (h : I.Compiled P) (ha : 0 < a)

theorem speed_cont (ha : 0 < a) : ContinuousOn (I.speed O) (Ici 0) :=
  (I.outer_cont O).mul ((I.switch ha).continuous.comp_continuousOn O.path)

theorem time_eq (t : ℝ) : I.speed O t = O.c t * I.W J a (O.v t) (O.s t) := by
  unfold speed outer W Sensor.weight den first second
  ring

include h ha

theorem direction (t : ℝ) (ht : 0 < t) :
    HasDerivAt O.v (I.speed O t • I.vector a (O.v t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hm := O.motion i t ht
  rw [h.motion _ ha _ _ (O.band _ ht.le).1,Pi.smul_apply,smul_eq_mul,← mul_assoc,
    ← I.time_eq] at hm
  exact hm

theorem turn {φ : ℝ → ℝ} {z : ℝ} (hturn : O.Turn z φ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt φ (I.speed O t * I.change a (O.v t)) t := by
  have hg := hturn.2.2 t ht
  rw [h.gain _ ha _ _ (O.band _ ht.le).1,← mul_assoc,← I.time_eq] at hg
  exact hg

theorem sign {t : ℝ} (ht : 0 ≤ t) :
    ∃ c : ℝ, 0 < c ∧ I.first a (O.v t) = c * I.first a (O.v 0) := by
  let F := I.first a
  let q (u : U) := fderiv ℝ F u (I.vector a u)
  have hc : ContDiff ℝ 1 F := I.switch ha
  have hd : Continuous q := (hc.continuous_fderiv one_ne_zero).clm_apply (I.vector_smooth a).continuous
  let r (s : ℝ) := I.outer O s * q (O.v s)
  have hr : ContinuousOn r (Ici 0) := (I.outer_cont O).mul (hd.comp_continuousOn O.path)
  refine ⟨Real.exp (time r t),Real.exp_pos _,real
    (hc.continuous.comp_continuousOn O.path) hr ?_ ht⟩
  intro s hs
  have H := ((hc.differentiable one_ne_zero (O.v s)).hasFDerivAt).comp_hasDerivAt s
    (I.direction O h ha s hs)
  convert H using 1
  rw [map_smul,smul_eq_mul]
  unfold r q speed F Function.comp
  ring

theorem frozen (hz : I.first a (O.v 0) = 0) (t : ℝ) (ht : 0 ≤ t) :
    P.gain a (O.v t) (O.s t) = 0 := by
  obtain ⟨c,_,he⟩ := I.sign O h ha ht
  rw [h.gain _ ha _ _ (O.band _ ht).1]
  change I.den _ _ _ _ * I.first a (O.v t) * _ * _ = 0
  rw [he,hz,mul_zero,mul_zero,zero_mul,zero_mul]

end Inspection
end Stability.Radial.Lift
