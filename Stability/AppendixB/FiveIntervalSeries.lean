import Stability.AppendixB.FiveIntervalBounds

/-! # Appendix B. Termwise integration along an arbitrary output trajectory -/

noncomputable section
namespace Stability.Five

open Real Set MeasureTheory intervalIntegral

variable {a b u r t : ℝ} {n N : ℕ} {j : ℕ → ℕ} {p c : ℕ → ℝ} {y : ℝ → ℝ}

def response (u r : ℝ) (j : ℕ → ℕ) (p c : ℕ → ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  g u t * ∑' n : ℕ, c n * cos (ω r n * t + p n) * cos ((j n:ℝ) * y t)

lemma response_eq :
    response u r j p c y t = ∑' n, c n * mode u r j p y n t := by
  rw [response, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold mode wave amp
  ring

lemma term_bound (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t)
    (hc : 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) :
    ‖c n * mode u r j p y n t‖ ≤ (1/2:ℝ)^n * g u t := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc.1]
  exact mul_le_mul (coefficient_bound hr hr' hc.2) (wave_bound hu ht)
    (abs_nonneg _) (by positivity)

lemma response_bound (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) :
    |response u r j p c y t| ≤ 2 * g u t := by
  have h n := term_bound (j := j) (p := p) (y := y) hu hr hr' ht (hc n)
  have hs := half_series.mul_right (g u t)
  rw [response_eq, ← Real.norm_eq_abs]
  exact (Summable.of_norm_bounded hs.summable h).hasSum.norm_le_of_bounded hs h

lemma term_uniform (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2) (ht : 0 ≤ t)
    (hc : 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) :
    ‖c n * mode u r j p y n t‖ ≤ (1/2:ℝ)^n * u :=
  (term_bound hu hr hr' ht hc).trans (mul_le_mul_of_nonneg_left (g_le hu ht) (by positivity))

lemma term_cont (hu : 0 < u) (ha : 0 ≤ a) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (fun t => c n * mode u r j p y n t) (Icc a b) :=
  continuousOn_const.mul (wave_cont hu ha hy)

lemma response_cont (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2) (ha : 0 ≤ a)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n)
    (hy : ContinuousOn y (Icc a b)) : ContinuousOn (response u r j p c y) (Icc a b) := by
  rw [show response u r j p c y = fun t => ∑' n, c n * mode u r j p y n t from
    funext fun _ => response_eq]
  exact continuousOn_tsum (f := fun n t => c n * mode u r j p y n t)
    (fun n => term_cont hu ha hy) (half_series.summable.mul_right u)
    (fun n _ ht => term_uniform hu hr hr' (ha.trans ht.1) (hc n))

lemma term_integral_series (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) :
    HasSum (fun n => c n * ∫ t in a..b, mode u r j p y n t)
      (∫ t in a..b, response u r j p c y t) := by
  let F (n : ℕ) (t : ℝ) := c n * mode u r j p y n t
  have hF (n : ℕ) : Integrable (F n) (volume.restrict (Ioc a b)) :=
    (term_cont hu ha hy).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : Summable fun n => ∫ t in Ioc a b, ‖F n t‖ := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
      ((half_series.summable.mul_right u).mul_right |b-a|)
    intro n
    have hbound : ∀ t ∈ uIoc a b, ‖‖F n t‖‖ ≤ (1/2:ℝ)^n * u := by
      rw [uIoc_of_le hab]
      intro t ht
      rw [norm_norm]
      exact term_uniform hu hr hr' (ha.trans ht.1.le) (hc n)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [intervalIntegral.integral_of_le hab, Real.norm_eq_abs] at hi
    exact (le_abs_self _).trans hi
  have h := hasSum_integral_of_summable_integral_norm hF hs
  simp_rw [← intervalIntegral.integral_of_le hab] at h
  simp only [F, intervalIntegral.integral_const_mul] at h
  simp_rw [response_eq]
  exact h

lemma displacement_series (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hc : ∀ n, 0 ≤ c n ∧ c n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt y (response u r j p c y t) t) :
    HasSum (fun n => c n * ∫ t in a..b, mode u r j p y n t) (y b - y a) := by
  have hs := term_integral_series (p := p) (j := j) hu hr hr' hc ha hab hy
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hy hd
    ((response_cont hu hr hr' ha hc hy).intervalIntegrable_of_Icc hab)] at hs
  exact hs

end Stability.Five

