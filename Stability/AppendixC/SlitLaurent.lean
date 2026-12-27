import Stability.AppendixC.SlitFourier

/-! # The contour increment at a positive integer

Expand the exponential of the inverse variable, integrate the
resulting modes, and remove the constant forcing mode. The resulting
Laurent functional has real values for rational Taylor coefficients. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology MeasureTheory
open Complex (I)

def weight (c : ℂ) (m : ℕ) : ℂ := c^m/(m.factorial:ℂ)

theorem exp_sum (c : ℂ) : HasSum (weight c) (Complex.exp c) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp c

theorem wave_add (n k : ℕ) (x : ℝ) : wave (n+k) x =
    wave n x * Complex.exp (-logPoint 0 x)^k := by
  rw [wave,wave,← Complex.exp_nat_mul,← Complex.exp_add]
  push_cast
  congr 1
  ring

def integrand (n : ℕ) (q : ℝ) (F : ℂ → ℂ) (k : ℕ) (x : ℝ) :=
  ((1-q:ℝ):ℂ) * weight (strength q) k *
    (wave (n+k) x * (F (Complex.exp (logPoint 0 x)) + I))

theorem integrand_sum (n : ℕ) (q : ℝ) (F : ℂ → ℂ) (x : ℝ) :
    HasSum (fun k => integrand n q F k x) (kernel n q F (logPoint 0 x)*I) := by
  let w := logPoint 0 x
  have hh := (exp_sum (strength q * Complex.exp (-w))).mul_right
    (((1-q:ℝ):ℂ)*wave n x*(F (Complex.exp w)+I))
  convert! hh using 1
  · funext k
    unfold integrand weight w
    rw [wave_add,mul_pow]
    ring
  unfold kernel forcing exponent wave w
  rw [show -(((n:ℝ):ℂ) * logPoint 0 x - (strength q:ℂ) * Complex.exp (-logPoint 0 x)) =
    (strength q:ℂ) * Complex.exp (-logPoint 0 x) + -((n:ℂ)*logPoint 0 x) by push_cast; ring,
    Complex.exp_add]
  linear_combination -(((1-q:ℝ):ℂ)*Complex.exp (strength q * Complex.exp (-logPoint 0 x))*
    Complex.exp (-(n*logPoint 0 x))*F (Complex.exp (logPoint 0 x))) * Complex.I_sq

theorem Fourier_const {n : ℕ} (hn : 0 < n) (F : ℂ → ℂ) (hc : Continuous F) :
    Fourier n (fun z => F z + I) = Fourier n F := by
  have h₁ : Continuous (fun x => wave n x * F (Complex.exp (logPoint 0 x))) :=
    (wave_cont n).mul (hc.comp (by unfold logPoint; fun_prop))
  have h₂ : Continuous (fun x => wave n x * I) := (wave_cont n).mul (continuous_const (y := I))
  have h₀ : (∫ x in (0:ℝ)..2*π, wave n x) = 0 := by
    simpa [hn.ne,hn.ne'] using integral_mode 0 n
  unfold Fourier
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,h₀,zero_mul,add_zero]

theorem jump_modes (n : ℕ) (q : ℝ) {F : ℂ → ℂ} (hc : Continuous F)
    (hb : ∀ z, ‖z‖ = 1 → ‖F z‖ ≤ 1) :
    HasSum (fun k => ∫ x in (0:ℝ)..2*π, integrand n q F k x) (jump n q F) := by
  have hi (k : ℕ) : Continuous (integrand n q F k) := by
    unfold integrand wave logPoint
    fun_prop
  have hs := ((exp_sum (strength q)).summable.norm.mul_left ‖((1-q:ℝ):ℂ)‖).mul_right 2
  refine sum_integral hi hs ?_ (integrand_sum n q F)
  intro k t
  rw [integrand,norm_mul,norm_mul,norm_mul,norm_wave,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := hb (Complex.exp (logPoint 0 t))
    (by simp [logPoint,Complex.norm_exp_ofReal_mul_I])
  exact (norm_add_le ..).trans (by rw [Complex.norm_I]; linarith)

def laurent (n : ℕ) (q : ℝ) (a : ℕ → ℂ) :=
  ∑' k, weight (strength q) k * a (n+k)

theorem jump_series {n : ℕ} (hn : 0 < n) (q : ℝ) {F : ℂ → ℂ} (hc : Continuous F)
    (hb : ∀ z, ‖z‖ = 1 → ‖F z‖ ≤ 1) {a : ℕ → ℂ}
    (hs : Summable (fun m => ‖a m‖))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m => a m * z^m) (F z)) :
    jump n q F = 2*(π:ℂ)*((1-q:ℝ):ℂ)*laurent n q a := by
  have he (k) : (∫ x in (0:ℝ)..2*π, integrand n q F k x) =
      2*(π:ℂ)*((1-q:ℝ):ℂ) * (weight (strength q) k * a (n+k)) := by
    unfold integrand
    rw [intervalIntegral.integral_const_mul]
    have h := (Fourier_const (n := n+k) (by omega) F hc).trans (Fourier_series hs hf _)
    unfold Fourier at h
    rw [h]
    ring
  rw [← (jump_modes n q hc hb).tsum_eq,laurent,← tsum_mul_left]
  exact tsum_congr he

theorem jump_zero_iff {n : ℕ} (hn : 0 < n) {F : ℂ → ℂ} (hc : Continuous F)
    (hb : ∀ z, ‖z‖ = 1 → ‖F z‖ ≤ 1) {a : ℕ → ℂ}
    (hs : Summable (fun m => ‖a m‖))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun m => a m * z^m) (F z)) :
    jump n (1/(1+n)) F = 0 ↔ laurent n (1/(1+n)) a = 0 := by
  have hq : (1:ℝ)/(1+n) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show (0:ℝ)<n by exact_mod_cast hn]
  rw [jump_series hn _ hc hb hs hf,mul_eq_zero,or_iff_right]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hq).ne')

end Stability.Slit
