import Stability.Section08.Test

/-! The rotations in Lemma 8.3 preserve each squared radius. The two
explicit phases give the input to the Fourier estimate. -/
noncomputable section
namespace Stability.Uniform
open Complex
open scoped ComplexConjugate

variable {y z : ℝ → ℂ}

theorem rotate_const
    (h : ∀ t, HasDerivAt z (I * (‖z t‖^2 : ℝ) * z t) t) (t : ℝ) :
    ‖z t‖^2 = ‖z 0‖^2 := by
  have hd (u : ℝ) : HasDerivAt (fun u => ‖z u‖^2) 0 u := by
    convert (h u).norm_sq using 1
    rw [real_inner_eq_re_inner ℂ, ← smul_eq_mul (I * (‖z u‖^2 : ℝ)) (z u),
      inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  exact is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0

private theorem spin_deriv (ω t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (ω * I * (s : ℂ)))
      (I * ω * exp (ω * I * (t : ℂ))) t := by
  convert (((hasDerivAt_id' t).ofReal_comp.const_mul ((ω : ℂ) * I)).cexp) using 1
  simp
  ring

theorem rotate_exists (z₀ : ℂ) :
    ∃ z : ℝ → ℂ, z 0 = z₀ ∧ ∀ t, HasDerivAt z (I * (‖z t‖^2 : ℝ) * z t) t := by
  refine ⟨fun t => z₀ * exp ((‖z₀‖^2 : ℝ) * I * (t : ℂ)), by simp, fun t => ?_⟩
  convert (spin_deriv (‖z₀‖^2) t).const_mul z₀ using 1
  have hnorm (ω : ℝ) : ‖exp (ω * I * (t : ℂ))‖ = 1 := by rw [norm_exp]; simp
  rw [norm_mul, hnorm, mul_one]
  ring

/-- Multiplying by the inverse phase makes the orbit constant. -/
theorem rotate_formula
    (h : ∀ t, HasDerivAt z (I * (‖z t‖^2 : ℝ) * z t) t) (t : ℝ) :
    z t = z 0 * exp ((‖z 0‖^2 : ℝ) * I * (t : ℂ)) := by
  have hd (u : ℝ) :
      HasDerivAt (fun u => z u * exp ((-‖z 0‖^2 : ℝ) * I * (u : ℂ))) 0 u := by
    convert (h u).mul (spin_deriv (-‖z 0‖^2) u) using 1
    rw [rotate_const h u]
    push_cast
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp only [ofReal_neg, neg_mul, exp_neg, ofReal_zero, mul_zero, exp_zero,
    mul_one, ← div_eq_mul_inv] at he
  exact (div_eq_iff (exp_ne_zero _)).mp he

theorem rotate_observe
    (hy : ∀ t, HasDerivAt y (I * (‖y t‖^2 : ℝ) * y t) t)
    (hz : ∀ t, HasDerivAt z (I * (‖z t‖^2 : ℝ) * z t) t)
    (ha : 0 < ‖z 0‖^2) (t : ℝ) :
    ((star (y t))^2 / (1 - z t ^ 2 / 2)).re =
      observe ((star (y 0))^2) (z 0 ^ 2 / 2) (‖z 0‖^2) (‖y 0‖^2 / ‖z 0‖^2) t := by
  have hp : -2 * ‖z 0‖^2 * (‖y 0‖^2 / ‖z 0‖^2) = -2 * ‖y 0‖^2 := by
    rw [mul_assoc, mul_div_cancel₀ _ ha.ne']
  have hy' : (star (y t))^2 =
      (star (y 0))^2 * exp ((-2 * ‖y 0‖^2 : ℝ) * I * (t : ℂ)) := by
    rw [rotate_formula hy t, star_def, map_mul, mul_pow, ← exp_conj,
      ← exp_nat_mul, map_mul, map_mul, conj_ofReal, conj_I, conj_ofReal]
    congr 2
    push_cast
    ring
  have hz' : z t ^ 2 / 2 =
      z 0 ^ 2 / 2 * exp ((2 * ‖z 0‖^2 : ℝ) * I * (t : ℂ)) := by
    rw [rotate_formula hz t, mul_pow, ← exp_nat_mul, div_mul_eq_mul_div]
    congr 3
    push_cast
    ring
  rw [hy', hz', observe, hp]

theorem rotate_bounds {x : ℂ} (hx : ‖x‖^2 ≤ 1) :
    1/4 ≤ ‖1 - x^2/2‖^2 ∧ ‖1 - x^2/2‖^2 ≤ 9/4 := by
  have hu := norm_sub_le (1 : ℂ) (x^2/2)
  have hl := norm_sub_norm_le (1 : ℂ) (x^2/2)
  rw [norm_one, norm_div, norm_pow, show ‖(2:ℂ)‖ = 2 by norm_num] at hu hl
  constructor
  · nlinarith
  · nlinarith [norm_nonneg (1 - x^2/2)]

theorem rotate_continuous
    (hy : ∀ t, HasDerivAt y (I * (‖y t‖^2 : ℝ) * y t) t)
    (hz : ∀ t, HasDerivAt z (I * (‖z t‖^2 : ℝ) * z t) t)
    (hsmall : ‖z 0‖^2 ≤ 1) :
    Continuous (fun t => ((star (y t))^2 / (1 - z t ^ 2 / 2)).re) := by
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have hd : Continuous z := continuous_iff_continuousAt.mpr fun t => (hz t).continuousAt
  have hn (t : ℝ) : 1 - z t ^ 2 / 2 ≠ 0 := by
    have h := (rotate_bounds ((rotate_const hz t).trans_le hsmall)).1
    intro he
    rw [he, norm_zero] at h
    norm_num at h
  exact continuous_re.comp ((hc.star.pow 2).div
    (continuous_const.sub ((hd.pow 2).div_const 2)) hn)

/-- Multiplication by the squared denominator clears the quotient even
when the denominator vanishes, using the total division convention. -/
theorem rotate_clear (y z : ℂ) :
    ‖1 - z^2/2‖^2 * ((star y)^2 / (1 - z^2/2)).re =
      ((star y)^2 * (1 - (star z)^2/2)).re := by
  have h (p q : ℂ) : ‖q‖^2 * (p / q).re = (p * conj q).re := by
    calc
      _ = (((‖q‖^2 : ℝ) : ℂ) * (p / q)).re := by
        rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      _ = _ := by
        rw [Complex.sq_norm, ← Complex.mul_conj]
        by_cases hq : q = 0
        · simp [hq]
        congr 1
        field_simp
  rw [h, star_def, map_sub, map_one, map_div₀, map_pow, map_ofNat]

end Stability.Uniform
