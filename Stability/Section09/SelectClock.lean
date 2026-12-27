import Stability.Section09.SelectMean

/-! # Two rotating unit coordinates and a reciprocal -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

def rotating (p : ℝ) (x : ℂ) := (p:ℂ)*I*x

def response (x u : ℂ) := I*x*u^2/2

def defect (x u : ℂ) := (1-x/2)*u-1

def test (b : ℝ) (y u : ℂ) := u * conj y - b

structure Motion (p : ℝ) (x y u : ℝ → ℂ) : Prop where
  dx : ∀ t, HasDerivAt x (rotating 1 (x t)) t
  dy : ∀ t, HasDerivAt y (rotating p (y t)) t
  du : ∀ t, HasDerivAt u (response (x t) (u t)) t

structure Valid (x y u : ℝ → ℂ) : Prop where
  left : ∀ t, ‖x t‖ = 1
  right : ∀ t, ‖y t‖ = 1
  reciprocal : ∀ t, defect (x t) (u t) = 0

variable {p b : ℝ} {x y u : ℝ → ℂ}

theorem rotating_eq (hx : ∀ t, HasDerivAt x (rotating p (x t)) t) (t : ℝ) :
    x t = x 0 * wave p t := by
  have h (s : ℝ) : HasDerivAt (fun s => x s * wave (-p) s) 0 s := by
    convert (hx s).mul (wave_derivative (-p) s) using 1
    unfold rotating
    push_cast
    ring
  have h₀ := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simp only [wave,realFrequencyExponential,ofReal_neg,neg_mul,exp_neg,ofReal_zero,mul_zero,
    exp_zero,mul_one,← div_eq_mul_inv] at h₀
  exact (div_eq_iff (exp_ne_zero _)).mp h₀

theorem Motion.force (hm : Motion p x y u) (hv : Valid x y u) (hp : 1 ≤ p) (hb : 0 < b)
    (hr : MeanZero fun t => (test b (y t) (u t)).re)
    (hi : MeanZero fun t => (test b (y t) (u t)).im) :
    ∃ j : ℕ, p = j+1 ∧ b = (1/2:ℝ)^(j+1) := by
  have hy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hm.dy t).continuousAt
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hm.du t).continuousAt
  have hl := shifted_limit (b := b) (hu.mul hy.star) hr hi
  have he : u * star y = ratio (x 0) (y 0) p := by
    funext t
    have h := sub_eq_zero.mp (hv.reciprocal t)
    simp only [Pi.mul_apply,Pi.star_apply,star_def,ratio,← rotating_eq hm.dx,
      ← rotating_eq hm.dy]
    rw [inv_eq_of_mul_eq_one_right h]
  erw [he] at hl
  exact integer (hv.left _) (hv.right _) hp hb hl

def reciprocal (t : ℝ) := (1 - wave 1 t / 2)⁻¹

theorem modulus (t : ℝ) : 1/2 ≤ ‖1 - wave 1 t / 2‖ := by
  have h := norm_sub_norm_le (1:ℂ) (wave 1 t / 2)
  rw [norm_one,norm_div,wave_norm,show ‖(2:ℂ)‖ = 2 by norm_num] at h
  linarith

theorem denom (t : ℝ) : 1 - wave 1 t / 2 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (modulus t))

theorem reciprocal_bound (t : ℝ) : ‖reciprocal t‖ ≤ 2 := by
  rw [reciprocal,norm_inv]
  exact (inv_anti₀ (by norm_num) (modulus t)).trans (by norm_num)

theorem oscillator (p : ℝ) : Motion p (wave 1) (wave p) reciprocal := by
  refine ⟨wave_derivative 1,wave_derivative p,fun t => ?_⟩
  unfold reciprocal response
  convert (((wave_derivative 1 t).div_const 2).const_sub 1).inv (denom t) using 1
  push_cast
  field_simp [denom t]

theorem normalized (p : ℝ) : Valid (wave 1) (wave p) reciprocal := by
  refine ⟨wave_norm 1,wave_norm p,fun t => ?_⟩
  rw [defect,reciprocal,mul_inv_cancel₀ (denom t),sub_self]

theorem oscillator_primitive (n : ℕ) :
    ∃ A : ℝ → ℂ, ∀ t, ‖A t‖ ≤ 2 ∧
      HasDerivAt A (test ((1/2:ℝ)^n) (wave n t) (reciprocal t)) t := by
  simpa only [ratio,one_mul,test,reciprocal,ofReal_pow,ofReal_div,ofReal_one,ofReal_ofNat]
    using primitive n

end Stability.Reward.Select
