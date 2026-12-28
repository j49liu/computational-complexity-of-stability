import Stability.AppendixD.WaveEstimate
import Stability.AppendixD.Offsets.Cutoff

/-! # The normalization and computable small parameter

The measured weight contains the factor s^(M+8). The constant κ
is the common leading coefficient of both harmonics. No real
approximation to either oscillatory integral enters the list code.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Clock Passage

def κ := 8*π^2 / 10^6
def height (m : ℕ) (s : ℝ) := κ * s^(2*m+8)
def densityBound (m : ℕ) (s A : ℝ) := A*s^(m+8)
def remainder (m : ℕ) (s C : ℝ) := C*s^(2*m+12)

theorem κ_range : 1/10^5 < κ ∧ κ < 1 := by
  unfold κ
  constructor <;> nlinarith [pi_gt_three,pi_lt_four]

theorem κ_pos : 0 < κ := by unfold κ; positivity

variable {m : ℕ} {s A C u k : ℝ}

theorem height_pos (m : ℕ) (hs : 0 < s) : 0 < height m s := mul_pos κ_pos (by positivity)

def Signal.scale (S : Signal A) (m : ℕ) (hs : 0 < s) : Signal (densityBound m s A) where
  W t := s^(m+8)*S.W t
  P := S.P
  weight := continuous_const.mul S.weight
  angle := S.angle
  wper t := by simp only [S.wper t]
  pper := S.pper
  bound t := by
    rw [abs_mul,abs_of_pos (pow_pos hs _),densityBound,mul_comm A]
    exact mul_le_mul_of_nonneg_left (S.bound t) (by positivity)

theorem Signal.scaled_bound (S : Signal A) (hs : 0 < s)
    (he : ‖moment S.W S.P k - (↑(8*π*s^m) : ℂ) * u * coeff (10^6) k‖ ≤ C*s^(m+4)) :
    Bound (S.scale m hs) k (height m s*u) (remainder m s C) := by
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hm : moment (S.scale m hs).W (S.scale m hs).P k =
      (↑(s^(m+8)) : ℂ)*moment S.W S.P k := by
    rw [moment,moment,← intervalIntegral.integral_const_mul]
    simp only [sample,scale,Complex.ofReal_mul,mul_assoc]
  have h' : (↑(height m s*u) : ℂ)*normalized k =
      (↑(s^(m+8)) : ℂ)*((↑(8*π*s^m) : ℂ)*u*coeff (10^6) k) := by
    unfold height κ normalized
    rw [show 2*m+8=m+8+m by omega,pow_add s (m+8) m]
    push_cast
    field_simp
  rw [Bound,hm,h',← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (pow_pos hs _)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ s^(m+8))).trans_eq ?_
  rw [remainder,show 2*m+12=m+8+(m+4) by omega,pow_add s (m+8) (m+4)]
  ring

structure Small (m : ℕ) (s A C : ℝ) : Prop where
  pos : 0 < s
  unit : s ≤ 1
  weight : 0 ≤ A
  coeff : 0 ≤ C
  linear : A*s ≤ 1/1024
  quadratic : A^2*s ≤ κ/65536
  harmonic : C*s ≤ κ/256

theorem Small.linear_bound (z : Small m s A C) : densityBound m s A ≤ 1/1024 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one z.pos.le z.unit
    (by omega : 1 ≤ m+8)) z.weight).trans (by simpa using z.linear)

theorem Small.quadratic_bound (z : Small m s A C) :
    densityBound m s A ^ 2 ≤ height m s * s / 65536 := by
  have hs := z.pos
  have h := pow_le_pow_of_le_one hs.le z.unit (by omega : 2*m+10 ≤ (m+8)*2)
  rw [densityBound,mul_pow,← pow_mul]
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg A)).trans
  rw [show 2*m+10 = 2*m+8+1+1 by omega,pow_succ s (2*m+8+1),pow_succ s (2*m+8),height]
  linarith [mul_le_mul_of_nonneg_right z.quadratic (by positivity : 0 ≤ s^(2*m+8)*s)]

theorem Small.err (z : Small m s A C) :
    remainder m s C ≤ height m s * s^3 / 256 := by
  rw [remainder,show 2*m+12 = 2*m+8+3+1 by omega,pow_succ,pow_add s (2*m+8) 3,height]
  have hs := z.pos
  linarith [mul_le_mul_of_nonneg_right z.harmonic (by positivity : 0 ≤ s^(2*m+8)*s^3)]

end Stability.Isolation.ClockTime
