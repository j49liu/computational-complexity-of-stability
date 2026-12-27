import Stability.Section07.IntegratingFactor

/-! Recover the positive-ray test from a continuous lift of the
argument without choosing branches along a moving path. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology MeasureTheory intervalIntegral
namespace Transport
open Complex

def Ray (x : ℂ) := 0 < x.re ∧ x.im = 0
def Starts (x : ℂ) (r z : ℝ) :=
  x ≠ 0 ∧ x = (‖x‖:ℂ) * Complex.exp (((z/r:ℝ):ℂ) * I)

theorem starts {x : ℂ} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ Ico (0:ℝ) (2 * Real.pi * r), Starts x r z := by
  have hp := Real.pi_pos
  have hn := neg_pi_lt_arg x
  have hu := arg_le_pi x
  by_cases h : 0 ≤ arg x
  · refine ⟨arg x * r,⟨mul_nonneg h hr.le,mul_lt_mul_of_pos_right (by linarith) hr⟩,hx,?_⟩
    rw [mul_div_cancel_right₀ _ hr.ne',norm_mul_exp_arg_mul_I]
  refine ⟨(arg x + 2*Real.pi) * r,⟨mul_nonneg (by linarith) hr.le,
    mul_lt_mul_of_pos_right (by linarith) hr⟩,hx,?_⟩
  rw [mul_div_cancel_right₀ _ hr.ne',ofReal_add,ofReal_mul,ofReal_ofNat,add_mul,
    Complex.exp_add,exp_two_pi_mul_I,mul_one,norm_mul_exp_arg_mul_I]

theorem ray {y q : ℝ → ℂ} {φ : ℝ → ℝ} {z r : ℝ}
    (hr : 0 < r) (h₀ : Starts (y 0) r z) (hc : ContinuousOn y (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt y (q t * y t) t)
    (hz : φ 0 = z) (hf : ContinuousOn φ (Ici 0))
    (hp : ∀ t, 0 < t → HasDerivAt φ (r * (q t).im) t) (j : ℕ)
    {t : ℝ} (ht : 0 ≤ t) (he : φ t = j * (2 * Real.pi * r)) : Ray (y t) := by
  have ha : φ t - r * (time q t).im = z := by
    have hconst := same (f := fun s => φ s - r * (time q s).im)
      (hf.sub (continuousOn_const.mul (Complex.continuous_im.comp (cont hq)).continuousOn)) (fun s hs => by
        have h : HasDerivAt (fun s => (time q s).im) (q s).im s :=
          imCLM.hasFDerivAt.comp_hasDerivAt s (clock_at hq hs.le)
        simpa using (hp s hs).fun_sub (h.const_mul r)) ht
    simpa [hz] using hconst
  have hi : (time q t).im + z / r = j * (2*Real.pi) := by
    field_simp
    linarith
  have hE : time q t + ((z/r : ℝ):ℂ) * I =
      ((time q t).re:ℂ) + (j:ℂ) * (2 * Real.pi * I) := by
    apply Complex.ext <;> simp [hi]
  have hy : y t = ((‖y 0‖ * Real.exp (time q t).re : ℝ):ℂ) := by
    rw [complex hc hq hd ht]
    nth_rw 1 [h₀.2]
    rw [mul_left_comm,← Complex.exp_add,hE,Complex.exp_add,
      exp_nat_mul_two_pi_mul_I,mul_one,ofReal_mul,ofReal_exp]
  rw [hy,Ray,ofReal_re,ofReal_im]
  exact ⟨mul_pos (norm_pos_iff.mpr h₀.1) (Real.exp_pos _),rfl⟩

end Transport
end Stability.Radial.Lift
