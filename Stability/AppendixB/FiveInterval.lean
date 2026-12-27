import Stability.AppendixB.FiveIntervalPeak
import Stability.AppendixB.FiveIntervalSeries

/-! # Appendix B, Lemma B.3. An interval estimate uniform in the initial phases

The absolute constant 16 works for every positive initial intensity u.
The bound r ≤ 1/2 is used only for the coefficients and the frequency gaps.
-/

noncomputable section
namespace Stability.Five

open Real Set MeasureTheory intervalIntegral

variable {a b u r : ℝ} {N : ℕ} {j : ℕ → ℕ} {p c : ℕ → ℝ} {y : ℝ → ℝ}

theorem nonpeak_sum (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) (hj : ∀ n, 0 < n → j n ≤ n)
    (hc₀ : c 0 = 0) (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (response u r j p c y t) t) :
    |y b - y a - c N * ∫ t in a..b, mode u r j p y N t| ≤ 16 * (u*r) := by
  have hs := displacement_series hu hr hr' hc ha hab hy hd
  have he := hs.sub (hasSum_ite_eq N (c N * ∫ t in a..b, mode u r j p y N t))
  rw [← Real.norm_eq_abs, show 16 * (u*r) = 2 * (u*r) * 8 by ring]
  apply he.norm_le_of_bounded (weighted_series.mul_left (2 * (u*r)))
  intro n
  by_cases hn : n = N
  · subst n
    simp only [ite_eq_left, sub_self, norm_zero]
    positivity
  · rw [ite_eq_right hn, sub_zero, Real.norm_eq_abs]
    exact nonpeak_estimate hu hr hr' hN hn hc₀ hj (hc n) ha hab hy
      (response_cont hu hr hr' ha hc hy) hd
      (fun t ht => response_bound hu hr hr' (ha.trans ht.1) hc)

/-- The retained mode ends at b at exact resonance, and otherwise at
the time 1/|ω| truncated to the interval [a,b]. -/
theorem five_interval (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) (hj : ∀ n, 0 < n → j n ≤ n)
    (hc₀ : c 0 = 0) (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (g u t * ∑' n : ℕ,
      c n * cos (ω r n * t + p n) * cos ((j n:ℝ) * y t)) t) :
    |y b - y a - c N * cos (p N) *
      ∫ t in a..cut (ω r N) a b, amp u (j N) y t| ≤ 16 * (u*r + (1 + j N)*c N) := by
  have hs := nonpeak_sum (p := p) hu hr hr' hN hj hc₀ hc ha hab hy hd
  have hp := peak_estimate (j := (j N:ℝ)) (p := p N) (v := ω r N) hu (Nat.cast_nonneg _)
    ha hab hy (response_cont (p := p) (j := j) hu hr hr' ha hc hy) hd
    (fun t ht => response_bound hu hr hr' (ha.trans ht.1) hc)
  have hcN := (hc N).1
  have hp' := mul_le_mul_of_nonneg_left hp hcN
  rw [← abs_of_nonneg hcN, ← abs_mul, abs_of_nonneg hcN] at hp'
  rw [mul_assoc]
  rw [mul_sub] at hp'
  apply (abs_sub_le _ (c N * ∫ t in a..b, mode u r j p y N t) _).trans
  apply (add_le_add hs hp').trans
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (j N)) hcN]

end Stability.Five

