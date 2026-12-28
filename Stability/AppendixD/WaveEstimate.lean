import Stability.AppendixD.MomentWave

/-! # From harmonic estimates to signed radial and phase errors

Normalizing the common integral by π/N gives a coefficient within
1/256 of the unit complex number of argument 2k. This leaves room
for both the approximation of the Fourier sum and the error made
when freezing the phase.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Clock Passage

def normalized (k : ℝ) := (10^6 : ℂ)*coeff (10^6) k / (π:ℂ)
def response (k x : ℝ) := osc k (x-2) * normalized k
def V (x : ℝ) := (response 2 x).re

variable {B k a b x h H E : ℝ} {θ : ℝ → ℝ}

theorem normalized_close (hk : |k| ≤ 2) : ‖normalized k - osc k 2‖ ≤ 1/256 := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [normalized,div_sub' hp,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  linarith [million_close hk,pi_gt_three]

theorem response_close (hk : |k| ≤ 2) (x : ℝ) : ‖response k x - osc k x‖ ≤ 1/256 := by
  rw [response,show osc k x = osc k (x-2) * osc k 2 by rw [← osc_add,sub_add_cancel],
    ← mul_sub,norm_mul,osc_norm,one_mul]
  exact normalized_close hk

theorem V_close (x : ℝ) : |V x - cos (2*x)| ≤ 1/256 := by
  simpa [V,cosine] using (cosine.sub _ _).trans
    (response_close (by norm_num : |(2:ℝ)| ≤ 2) x)

theorem V_range (x : ℝ) : |V x| ≤ 2 ∧ (Near x → 1/2 ≤ V x) := by
  have hs := abs_le.mp (V_close x)
  exact ⟨abs_le.mpr (by constructor <;> linarith [neg_one_le_cos (2*x),cos_le_one (2*x)]),
    fun hx => by linarith [cos_near hx]⟩

def Bound (S : Signal B) (k u E : ℝ) :=
  ‖moment S.W S.P k - (u:ℂ)*normalized k‖ ≤ E

variable {S : Signal B}

theorem Bound.estimate (t : Bound S k h E) (L : Projection)
    (hk : |k| ≤ 2) (ht : θ b = θ a + 2*π) (x : ℝ) :
    |(S.wave L hk).mean θ a b x - h*L.L (response k x)| ≤ E := by
  rw [S.mean L hk ht,← smul_eq_mul h,← map_smul]
  apply (L.sub _ _).trans
  rw [response,Complex.real_smul,mul_left_comm (h:ℂ),← mul_sub,norm_mul,osc_norm,one_mul]
  exact t

theorem Bound.first (t : Bound S 1 h E) (he : E ≤ h/64)
    (hh : 0 ≤ h) (ht : θ b = θ a + 2*π) (x : ℝ) :
    |S.phase.mean θ a b x - h*sin x| ≤ h/32 := by
  have hd : |(response 1 x).im - sin x| ≤ 1/256 := by
    simpa [sine] using (sine.sub _ _).trans (response_close (by norm_num : |(1:ℝ)| ≤ 2) x)
  have hl : |S.phase.mean θ a b x - h * (response 1 x).im| ≤ E := t.estimate sine _ ht x
  obtain ⟨h₁,h₂⟩ := abs_le.mp hl
  obtain ⟨h₃,h₄⟩ := abs_le.mp hd
  rw [abs_le]
  constructor <;> nlinarith

theorem Bound.second (t : Bound S 2 h E) (ht : θ b = θ a + 2*π) (x : ℝ) :
    |S.radial.mean θ a b x - h*V x| ≤ E := t.estimate cosine _ ht x

theorem Bound.hom (t : Bound S 2 (-h) E) (he : E ≤ h/16)
    (hh : 0 ≤ h) (ht : θ b = θ a + 2*π) (x : ℝ) :
    -h*cos (2*x)-h/8 ≤ S.radial.mean θ a b x ∧
    S.radial.mean θ a b x ≤ -h*cos (2*x)+h/8 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (t.second ht x)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (V_close x)
  constructor <;> nlinarith

end Stability.Isolation.ClockTime
