import Stability.AppendixB.FiveIntervalCore

/-! # Appendix B. Uniform estimates for the nonresonant modes -/

noncomputable section
namespace Stability.Five

open Real Set MeasureTheory intervalIntegral

variable {a b u r : ℝ} {n N : ℕ} {j : ℕ → ℕ} {p c : ℕ → ℝ} {y dy : ℝ → ℝ}

lemma half_series : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1) using 1
  norm_num

lemma weighted_series : HasSum (fun n : ℕ => (3+(n:ℝ)) * (1/2:ℝ)^n) 8 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)
  convert (half_series.mul_left 3).add h using 1
  · ext n
    ring
  · norm_num

lemma coefficient_decay (hr : 0 < r)
    (hc : c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) : c n ≤ (1/2:ℝ)^n * r^n := by
  apply hc.trans
  rw [← inv_pow, ← one_div]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show n ≤ n^2 by nlinarith))
    (by positivity)

lemma coefficient_bound (hr : 0 < r) (hr' : r ≤ 1 / 2)
    (hc : c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) : c n ≤ (1/2:ℝ)^n :=
  (coefficient_decay hr hc).trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ hr.le (by linarith)))

lemma frequency_gap (hr : 0 < r) (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) (hn : n ≠ N) :
    r^2 / 2 ≤ |ω r n| := by
  have h₁ : 1 ≤ |(n:ℝ) - N| := by
    rcases hn.lt_or_gt with h|h
    · have hh : (n:ℝ)+1 ≤ N := by exact_mod_cast h
      linarith [neg_le_abs ((n:ℝ)-N)]
    · have hh : (N:ℝ)+1 ≤ n := by exact_mod_cast h
      linarith [le_abs_self ((n:ℝ)-N)]
  have h₂ : 1/2 ≤ |(n:ℝ) - 2/r^2| := by
    rw [abs_sub_comm] at hN
    linarith [abs_sub_le (n:ℝ) (2/r^2) N]
  rw [show ω r n = ((n:ℝ)-2/r^2)*r^2 by
    unfold ω; rw [sub_mul, div_mul_cancel₀ _ (by positivity)], abs_mul,
    abs_of_nonneg (sq_nonneg r)]
  linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)]

lemma low_freq_gap (hr' : r ≤ 1/2) (hr : 0 < r) (hn : n ≤ 2) :
    1 ≤ |ω r n| := by
  have hn' : (n:ℝ) ≤ 2 := by exact_mod_cast hn
  apply le_trans _ (neg_le_abs _)
  unfold ω
  nlinarith [mul_le_mul_of_nonneg_right hn' (sq_nonneg r)]

lemma coefficient_over_freq (hr : 0 < r) (hr' : r ≤ 1/2)
    (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) (hn : n ≠ N) (hn' : 0 < n)
    (hc : c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) :
    c n / |ω r n| ≤ 2 * (1/2:ℝ)^n * r := by
  have hw := frequency_gap hr hN hn
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hw)]
  apply (coefficient_decay hr hc).trans
  have hr₁ : r ≤ 1 := by linarith
  rcases le_or_gt n 2 with h|h
  · calc
      _ ≤ (1/2:ℝ)^n * r^1 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁ hn') (by positivity)
      _ ≤ 2 * (1/2:ℝ)^n * r * 1 := by rw [pow_one, mul_one]; linarith [show 0 ≤ (1/2:ℝ)^n * r by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (low_freq_gap hr' hr h) (by positivity)
  · calc
      _ ≤ (1/2:ℝ)^n * r^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr₁ h) (by positivity)
      _ = 2 * (1/2:ℝ)^n * r * (r^2 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

def mode (u r : ℝ) (j : ℕ → ℕ) (p : ℕ → ℝ) (y : ℝ → ℝ) (n : ℕ) :=
  wave u (j n) (ω r n) (p n) y

lemma nonpeak_estimate (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) (hn : n ≠ N) (hc₀ : c 0 = 0)
    (hj : ∀ n, 0 < n → j n ≤ n)
    (hc : 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n)
    (ha : 0 ≤ a) (hab : a ≤ b) (hy : ContinuousOn y (Icc a b))
    (hdy : ContinuousOn dy (Icc a b)) (hder : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (hd : ∀ t ∈ Icc a b, |dy t| ≤ 2 * g u t) :
    |c n * ∫ t in a..b, mode u r j p y n t| ≤ 2 * (u*r) * ((3 + (n:ℝ)) * (1/2:ℝ)^n) := by
  rcases n.eq_zero_or_pos with h|hn'
  · rw [h, hc₀, zero_mul, abs_zero]; positivity
  have hv := abs_pos.mp (lt_of_lt_of_le (by positivity) (frequency_gap hr hN hn))
  have hj' : (j n:ℝ) ≤ n := by exact_mod_cast hj n hn'
  rw [abs_mul, abs_of_nonneg hc.1]
  calc
    _ ≤ c n * ((3 + (j n:ℝ)) * g u a / |ω r n|) :=
      mul_le_mul_of_nonneg_left
        (oscillatory hu (Nat.cast_nonneg _) ha hab hv hy hdy hder hd) hc.1
    _ = (c n / |ω r n|) * ((3 + (j n:ℝ)) * g u a) := by ring
    _ ≤ 2 * (1/2:ℝ)^n * r * ((3 + (n:ℝ)) * u) := by
      have hg := g_pos hu ha
      gcongr
      · exact coefficient_over_freq hr hr' hN hn hn' hc.2
      · exact g_le hu ha
    _ = _ := by ring

end Stability.Five

