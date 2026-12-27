import Mathlib

/-! # Appendix B. Oscillatory integral estimate for the five-dimensional system -/

noncomputable section
namespace Stability.Five

open Real Set MeasureTheory intervalIntegral

def g (u t : ℝ) := u / (1 + 2 * u * t)

def ω (r : ℝ) (n : ℕ) := n * r ^ 2 - 2

def amp (u j : ℝ) (y : ℝ → ℝ) (t : ℝ) := g u t * cos (j * y t)

def wave (u j v p : ℝ) (y : ℝ → ℝ) (t : ℝ) :=
  cos (v * t + p) * amp u j y t

variable {a b u j v p t : ℝ} {y : ℝ → ℝ}

lemma g_pos (hu : 0 < u) (ht : 0 ≤ t) : 0 < g u t := by
  unfold g
  positivity

lemma g_le (hu : 0 < u) (ht : 0 ≤ t) : g u t ≤ u :=
  div_le_self hu.le (by simpa using mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu.le) ht)

lemma tg_le (hu : 0 < u) (ht : 0 ≤ t) : t * g u t ≤ 1 / 2 := by
  unfold g
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

lemma g_deriv (hu : 0 < u) (ht : 0 ≤ t) :
    HasDerivAt (g u) (-2 * (g u t) ^ 2) t := by
  unfold g
  convert (hasDerivAt_const t u).div (((hasDerivAt_id' t).const_mul (2*u)).const_add 1)
    (by change 1 + 2 * u * t ≠ 0; positivity) using 1
  rw [div_pow]; ring

lemma g_cont (hu : 0 < u) (ha : 0 ≤ a) : ContinuousOn (g u) (Icc a b) :=
  fun _ ht => (g_deriv hu (ha.trans ht.1)).continuousAt.continuousWithinAt

lemma amp_cont (hu : 0 < u) (ha : 0 ≤ a) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (amp u j y) (Icc a b) :=
  (g_cont hu ha).mul (continuous_cos.comp_continuousOn (continuousOn_const.mul hy))

lemma wave_cont (hu : 0 < u) (ha : 0 ≤ a) (hy : ContinuousOn y (Icc a b)) :
    ContinuousOn (wave u j v p y) (Icc a b) :=
  (Continuous.continuousOn (by fun_prop : Continuous fun t => cos (v * t + p))).mul
    (amp_cont hu ha hy)

lemma amp_bound (hu : 0 < u) (ht : 0 ≤ t) : |amp u j y t| ≤ g u t := by
  rw [amp, abs_mul, abs_of_pos (g_pos hu ht)]
  exact mul_le_of_le_one_right (g_pos hu ht).le (abs_cos_le_one _)

lemma wave_bound (hu : 0 < u) (ht : 0 ≤ t) : |wave u j v p y t| ≤ g u t := by
  rw [wave, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (amp_bound hu ht)


variable {dy : ℝ → ℝ}

def ampD (u j : ℝ) (y dy : ℝ → ℝ) (t : ℝ) :=
  -2 * (g u t)^2 * cos (j * y t) + g u t * (-sin (j * y t) * (j * dy t))

lemma ampD_bound (hu : 0 < u) (ht : 0 ≤ t) (hj : 0 ≤ j) (hd : |dy t| ≤ 2 * g u t) :
    |ampD u j y dy t| ≤ (1 + j) * (2 * g u t ^ 2) := by
  have hg := (g_pos hu ht).le
  unfold ampD
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_neg, abs_of_nonneg hg, abs_pow, abs_of_nonneg hj,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ 2 * g u t ^ 2 * 1 + g u t * (1 * (j * (2 * g u t))) := by
      gcongr
      · exact abs_cos_le_one _
      · exact abs_sin_le_one _
    _ = _ := by ring

lemma integral_g_sq (hu : 0 < u) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 2 * g u t ^ 2) = g u a - g u b := by
  have hg := g_cont (b := b) hu ha
  have he : (∫ t in a..b, -2 * g u t ^ 2) = g u b - g u a :=
    integral_eq_sub_of_hasDerivAt_of_le hab hg
      (fun t ht => g_deriv hu (ha.trans ht.1.le))
      (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
  rw [intervalIntegral.integral_const_mul] at he ⊢
  linarith

lemma oscillatory (hu : 0 < u) (hj : 0 ≤ j) (ha : 0 ≤ a) (hab : a ≤ b) (hv : v ≠ 0)
    (hy : ContinuousOn y (Icc a b)) (hdy : ContinuousOn dy (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (hd : ∀ t ∈ Icc a b, |dy t| ≤ 2 * g u t) :
    |∫ t in a..b, wave u j v p y t| ≤ (3+j) * g u a / |v| := by
  have hg := g_cont (b := b) hu ha
  have hA := amp_cont (j := j) hu ha hy
  have hD : ContinuousOn (ampD u j y dy) (Icc a b) := by unfold ampD; fun_prop
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := a) (b := b) (u := amp u j y) (v := fun t => sin (v*t+p))
    (u' := ampD u j y dy) (v' := fun t => cos (v*t+p) * v)
    (by rw [uIcc_of_le hab]; exact hA) (by fun_prop)
    (by
      rw [min_eq_left hab, max_eq_right hab]
      intro t ht
      exact (g_deriv hu (ha.trans ht.1.le)).fun_mul ((hder t ht).const_mul j).cos)
    (by
      intro t _
      simpa using (((hasDerivAt_id' t).const_mul v).add_const p).sin)
    (hD.intervalIntegrable_of_Icc hab)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hb : 0 ≤ b := ha.trans hab
  have he : |∫ t in a..b, ampD u j y dy t * sin (v*t+p)| ≤ (1+j) * (g u a - g u b) := by
    rw [← integral_g_sq hu ha hab, ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le hab _
      (ContinuousOn.intervalIntegrable_of_Icc hab (by fun_prop))
    exact Filter.Eventually.of_forall fun t ht => by
      have ht' : t ∈ Icc a b := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (ampD_bound hu (ha.trans ht'.1) hj (hd t ht'))
  have hprod (t : ℝ) (ht : 0 ≤ t) : |amp u j y t * sin (v*t+p)| ≤ g u t := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (amp_bound hu ht)
  rw [le_div_iff₀ (abs_pos.mpr hv), ← abs_mul, ← intervalIntegral.integral_mul_const]
  have hmul (t : ℝ) : wave u j v p y t * v = amp u j y t * (cos (v*t+p) * v) := by
    unfold wave
    ring
  simp_rw [hmul]
  rw [ibp]
  have h₁ := abs_le.mp (hprod a ha)
  have h₂ := abs_le.mp (hprod b hb)
  have h₃ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith [mul_nonneg hj (g_pos hu hb).le, g_pos hu ha]

end Stability.Five

