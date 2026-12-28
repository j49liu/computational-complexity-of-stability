import Stability.AppendixD.PhaseStep
import Stability.AppendixD.Clock.Concentration

/-! # Recovering the physical sine and cosine from complex moments

We correct the phase by two radians. The error in replacing the
argument of the first moment by two is kept in the phase estimate.
This avoids a choice of branch for the complex argument.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Set intervalIntegral Clock Passage

structure Projection where
  L : ℂ →L[ℝ] ℝ
  small : ∀ z, |L z| ≤ ‖z‖

def sine : Projection := ⟨Complex.imCLM,Complex.abs_im_le_norm⟩
def cosine : Projection := ⟨Complex.reCLM,Complex.abs_re_le_norm⟩

structure Signal (B : ℝ) where
  W : ℝ → ℝ
  P : ℝ → ℝ
  weight : Continuous W
  angle : Continuous P
  wper : Function.Periodic W (2*π)
  pper : Function.Periodic P (2*π)
  bound : ∀ t, |W t| ≤ B

variable {B k : ℝ}

theorem Projection.sub (L : Projection) (z w : ℂ) :
    |L.L z - L.L w| ≤ ‖z-w‖ := by rw [← map_sub]; exact L.small _

def Signal.wave (S : Signal B) (L : Projection) (hk : |k| ≤ 2) : Wave B where
  value t x := L.L (osc k (x-2) * sample S.W S.P k t)
  cont x := by
    have hw := S.weight
    have hp := S.angle
    unfold sample osc
    fun_prop
  size t x := by
    refine (L.small _).trans ?_
    rw [norm_mul,osc_norm,one_mul,sample_norm]
    exact S.bound t
  lip t x y := by
    apply (L.sub _ _).trans
    rw [← sub_mul,norm_mul,sample_norm]
    have hb := (abs_nonneg _).trans (S.bound t)
    have he := osc_lip k (y-2) (x-2)
    rw [sub_sub_sub_cancel_right] at he
    rw [mul_right_comm]
    exact mul_le_mul (he.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _)))
      (S.bound t) (abs_nonneg _) (by positivity)

def Signal.phase (S : Signal B) := S.wave sine (by norm_num : |(1:ℝ)| ≤ 2)
def Signal.radial (S : Signal B) := S.wave cosine (by norm_num : |(2:ℝ)| ≤ 2)

@[simp] theorem osc_im (k x : ℝ) : (osc k x).im = sin (k*x) := by
  rw [osc,← Complex.cos_add_sin_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,add_zero,zero_add,mul_one]

@[simp] theorem osc_re (k x : ℝ) : (osc k x).re = cos (k*x) := by
  rw [osc,← Complex.cos_add_sin_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem Signal.phase_value (S : Signal B) (t x : ℝ) :
    S.phase.value t x = S.W t * sin (x-2+S.P t) := by
  change (osc 1 (x-2) * ((S.W t : ℂ)*osc 1 (S.P t))).im = _
  rw [mul_left_comm,← osc_add]
  simp

theorem Signal.radial_value (S : Signal B) (t x : ℝ) :
    S.radial.value t x = S.W t * cos (2*(x-2+S.P t)) := by
  change (osc 2 (x-2) * ((S.W t : ℂ)*osc 2 (S.P t))).re = _
  rw [mul_left_comm,← osc_add]
  simp

theorem Signal.mean (S : Signal B) (L : Projection) (hk : |k| ≤ 2) {θ : ℝ → ℝ} {a b : ℝ}
    (ht : θ b = θ a + 2*π) (x : ℝ) :
    (S.wave L hk).mean θ a b x = L.L (osc k (x-2) * moment S.W S.P k) := by
  have hp : Function.Periodic (sample S.W S.P k) (2*π) := by
    intro t
    simp only [sample,S.wper t,S.pper t]
  have hi := sample_integrable (S.weight.intervalIntegrable (θ a) (θ b)) S.angle.measurable k
  change (∫ t in θ a..θ b, L.L (osc k (x-2) * sample S.W S.P k t)) = _
  rw [L.L.intervalIntegral_comp_comm (hi.const_mul _),intervalIntegral.integral_const_mul,
    ht,hp.intervalIntegral_add_eq _ 0,zero_add]
  rfl

end Stability.Isolation.ClockTime
