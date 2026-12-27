import Stability.Section07.FirstSign

/-! Complex transport for the success marker. The logarithmic
derivative is specified before division, including at zeros of Q. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Inspection
open Sensor Transport
variable (I : Inspection) {J : ℕ} {P : Patch J} {a : ℝ} (O : P.Orbit a)

structure Marker (a : ℝ) where
  Q : U → ℂ
  H : U → ℂ
  smooth : ContDiff ℝ 1 Q
  regular : Continuous H
  chain : ∀ u, fderiv ℝ Q u (I.vector a u) = H u * Q u
  value : ∀ u, (H u).im = readAt a u I.g
  zero : ∀ u, Q u = 0 → readAt a u I.g = 0
  up : ∀ u, Ray (Q u) → 0 < readAt a u I.g
  outside : ∀ u, Ray (Q u) → ∀ s, 0 < s → 1 ≤ I.second a u s

namespace Marker
variable {I} (M : I.Marker a)

def rate (t : ℝ) := (I.speed O t : ℂ) * M.H (O.v t)

variable (h : I.Compiled P) (ha : 0 < a)

include ha in
theorem continuous : ContinuousOn (M.rate O) (Ici 0) :=
  (Complex.continuous_ofReal.comp_continuousOn (I.speed_cont O ha)).mul
    (M.regular.comp_continuousOn O.path)

include h ha
theorem deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => M.Q (O.v s)) (M.rate O t * M.Q (O.v t)) t := by
  have hd := ((M.smooth.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
    (I.direction O h ha t ht)
  convert hd using 1
  · rfl
  rw [map_smul,M.chain,Complex.real_smul,rate,mul_assoc]

theorem vanishes (hz : M.Q (O.v 0) = 0) (t : ℝ) (ht : 0 ≤ t) :
    P.gain a (O.v t) (O.s t) = 0 := by
  have hy : M.Q (O.v t) = 0 := by
    have hh := complex (y := fun r => M.Q (O.v r))
      (M.smooth.continuous.comp_continuousOn O.path) (M.continuous O ha) (M.deriv O h ha) ht
    simpa [hz] using hh
  rw [h.gain _ ha _ _ (O.band t ht).1,change,M.zero _ hy,mul_zero,mul_zero]

theorem cut {φ : ℝ → ℝ} {z : ℝ} (hr : 0 < (I.scale:ℝ))
    (hz : Starts (M.Q (O.v 0)) I.scale z) (hturn : O.Turn z φ)
    (j : ℕ) {t : ℝ} (ht : 0 < t) (he : φ t = j * (2 * Real.pi * (I.scale:ℝ))) :
    Ray (M.Q (O.v t)) := by
  apply ray hr hz (M.smooth.continuous.comp_continuousOn O.path)
    (M.continuous O ha) (M.deriv O h ha) hturn.1 hturn.2.1 _ j ht.le he
  intro s hs
  convert I.turn O h ha hturn s hs using 1
  simp only [rate,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    M.value,change]
  ring

theorem oriented {t : ℝ} (ht : 0 ≤ t) (hr : 0 < (I.scale : ℝ))
    (hray : Ray (M.Q (O.v t))) :
    ∃ c : ℝ, 0 < c ∧ P.gain a (O.v t) (O.s t) = c * I.first a (O.v 0) := by
  obtain ⟨d,hd,he⟩ := I.sign O h ha ht
  have hs := (O.band _ ht).1
  have hg : 0 < I.change a (O.v t) := mul_pos hr (M.up _ hray)
  have hp := zero_lt_one.trans_le (M.outside _ hray _ hs)
  refine ⟨I.den J a (O.v t) (O.s t) * I.second a (O.v t) (O.s t) *
    I.change a (O.v t) * d,?_,?_⟩
  · have := I.den_pos J ha (O.v t) hs
    positivity
  rw [h.gain _ ha _ _ hs]
  change I.den J a (O.v t) (O.s t) * I.first a (O.v t) * I.second a (O.v t) (O.s t) *
    I.change a (O.v t) = _
  rw [he]
  ring

end Marker
end Inspection
end Stability.Radial.Lift
