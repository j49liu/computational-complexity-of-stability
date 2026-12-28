import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The smooth primitive of one pulse minus its mean

A single arctangent with a positive denominator avoids branch choices
at the endpoints. On an open arc it is the difference of the two
principal arctangents used to prescribe the phase jumps. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Set

def den (u t : ℝ) := sin (t/2)^2 + u * cos (t/2)^2

theorem den_pos {u : ℝ} (hu : 0 < u) (t : ℝ) : 0 < den u t := by
  unfold den
  by_cases hs : sin (t/2) = 0
  · have hh := sin_sq_add_cos_sq (t/2)
    rw [hs,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] at hh ⊢
    rwa [hh,mul_one]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hs) (by positivity)

theorem den_formula (u t : ℝ) :
    den u t = (1-cos t)/2 + u*((1+cos t)/2) := by
  have hc := cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  rw [den,sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hc]
  ring

def smooth (u t : ℝ) :=
  arctan (((1-u) * sin (t/2) * cos (t/2)) / den u t)

theorem smooth_periodic (u : ℝ) : Function.Periodic (smooth u) (2*π) := by
  intro t
  simp [smooth,den,show (t+2*π)/2 = t/2+π by ring,sin_add_pi,cos_add_pi]

private theorem slope {s c u : ℝ} (h : s^2+c^2 = 1)
    (h₁ : 0 < s^2+u*c^2) (h₂ : 0 < s^2+u^2*c^2) :
    1 / (1 + ((1-u)*s*c/(s^2+u*c^2))^2) *
      ((((1-u)*(c/2)*c+(1-u)*s*(-s/2)) * (s^2+u*c^2) -
        (1-u)*s*c*(2*s*(c/2)+u*(2*c*(-s/2)))) / (s^2+u*c^2)^2) =
      u/(2*(s^2+u^2*c^2))-1/2 := by
  have hc : 1 + ((1-u)*s*c/(s^2+u*c^2))^2 =
      (s^2+u^2*c^2)/(s^2+u*c^2)^2 := by
    field_simp
    linear_combination (s^2+u^2*c^2) * h
  rw [hc]
  field_simp
  linear_combination ((1-u)*(u*c^2-s^2)+u) * h

theorem smooth_deriv {u : ℝ} (hu : 0 < u) (t : ℝ) :
    HasDerivAt (smooth u) (u/(2*den (u^2) t)-1/2) t := by
  have hd := (hasDerivAt_id' t).div_const 2
  have hs := hd.sin
  have hc := hd.cos
  have h := (((hs.const_mul (1-u)).mul hc).div
    ((hs.pow 2).add ((hc.pow 2).const_mul u)) (den_pos hu t).ne').arctan
  apply h.congr_deriv
  simpa only [den,div_eq_mul_inv,pow_one,Nat.cast_ofNat,Nat.reduceSub,one_mul,Pi.pow_apply,Pi.add_apply,Pi.mul_apply,Pi.inv_apply] using
    slope (sin_sq_add_cos_sq (t/2)) (den_pos hu _) (den_pos (sq_pos_of_pos hu) _)

def cotHalf (t : ℝ) := cos (t/2) / sin (t/2)

private theorem smooth_difference {u t : ℝ} (hu : 0 < u) (ht : sin (t/2) ≠ 0) :
    smooth u t = arctan (cotHalf t) - arctan (u * cotHalf t) := by
  have h : cotHalf t * (-(u * cotHalf t)) < 1 := by
    nlinarith [mul_nonneg hu.le (sq_nonneg (cotHalf t))]
  rw [sub_eq_add_neg,← arctan_neg,arctan_add h]
  unfold smooth
  congr 1
  have hh := den_pos hu t
  unfold den at hh ⊢
  unfold cotHalf at h ⊢
  have hp := sub_pos.mpr h
  rw [div_eq_div_iff hh.ne' hp.ne']
  field_simp
  ring

theorem cotHalf_angle {t : ℝ} (ht : 0 < t) (hb : t < 2*π) :
    arctan (cotHalf t) = π/2-t/2 := by
  rw [← arctan_tan (x := π/2-t/2) (by linarith) (by linarith),
    tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div]
  rfl

theorem smooth_right {u t : ℝ} (hu : 0 < u) (ht : 0 < t) (hb : t < 2*π) :
    smooth u t = π/2 - t/2 - arctan (u * cotHalf t) := by
  rw [smooth_difference hu (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne',
    cotHalf_angle ht hb]

theorem smooth_left {u t : ℝ} (hu : 0 < u) (ht : -(2*π) < t) (hb : t < 0) :
    smooth u t = -π/2 - t/2 - arctan (u * cotHalf t) := by
  have h := smooth_right (t := -t) hu (by linarith) (by linarith)
  have he : smooth u (-t) = -smooth u t := by
    simp [smooth,den,neg_div,cos_neg,sin_neg,arctan_neg]
  have hc : cotHalf (-t) = -cotHalf t := by simp [cotHalf,neg_div,div_neg]
  rw [he,hc,mul_neg,arctan_neg] at h
  linarith

end Stability.Isolation.Clock
