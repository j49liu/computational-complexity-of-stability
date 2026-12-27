import Stability.AppendixB.FiveIntervalCore

/-! # Appendix B. Retaining the nearest frequency up to one radian -/

noncomputable section
namespace Stability.Five

open Real Set MeasureTheory intervalIntegral

/-- Right endpoint after cutting off the retained integral.
If the interval starts after the cutoff, the retained integral has length zero. -/
def cut (v a b : ℝ) := if v = 0 then b else max a (min b (1 / |v|))

@[simp] theorem cut_zero (a b : ℝ) : cut 0 a b = b := by simp [cut]

variable {a b u j v p t : ℝ} {y dy : ℝ → ℝ}

theorem cut_mem (v : ℝ) (hab : a ≤ b) : cut v a b ∈ Icc a b := by
  unfold cut
  split
  · exact ⟨hab, le_rfl⟩
  · exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma cut_length (ha : 0 ≤ a) :
    |v| * (cut v a b - a) ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  have ht : 0 ≤ 1 / |v| := by positivity
  have hcut : cut v a b ≤ a + 1 / |v| := by
    rw [cut, ite_eq_right hv]
    exact max_le (le_add_of_nonneg_right ht)
      ((min_le_right _ _).trans (le_add_of_nonneg_left ha))
  calc
    _ ≤ |v| * (1 / |v|) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = 1 := by field_simp

lemma cut_before_end (h : cut v a b < b) : v ≠ 0 ∧ 1 / |v| ≤ cut v a b := by
  have hv : v ≠ 0 := by rintro rfl; simp at h
  refine ⟨hv, ?_⟩
  rw [cut, ite_eq_right hv] at h ⊢
  have ht : 1 / |v| ≤ b := by
    by_contra! hn
    rw [min_eq_left hn.le] at h
    exact (not_le.mpr h) (le_max_right _ _)
  rw [min_eq_right ht]
  exact le_max_right _ _

lemma phase_bound (hu : 0 < u) (ht : 0 ≤ t) :
    |wave u j v p y t - cos p * amp u j y t| ≤ |v| / 2 := by
  have hphase := abs_cos_sub_cos_le (v * t + p) p
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ht] at hphase
  rw [wave, ← sub_mul, abs_mul]
  calc
    _ ≤ |v| * t * g u t :=
      mul_le_mul hphase (amp_bound hu ht) (abs_nonneg _) (by positivity)
    _ ≤ |v| / 2 := by
      rw [mul_assoc]
      linarith [mul_le_mul_of_nonneg_left (tg_le hu ht) (abs_nonneg v)]

lemma early_estimate (hu : 0 < u) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) :
    |(∫ t in a..cut v a b, wave u j v p y t) -
      cos p * ∫ t in a..cut v a b, amp u j y t| ≤ 1 / 2 := by
  obtain ⟨hac,hcb⟩ := cut_mem v hab
  have hy' := hy.mono (Icc_subset_Icc le_rfl hcb)
  have hA : ContinuousOn (fun t => cos p * amp u j y t) (Icc a (cut v a b)) :=
    continuousOn_const.mul (amp_cont hu ha hy')
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((wave_cont hu ha hy').intervalIntegrable_of_Icc hac) (hA.intervalIntegrable_of_Icc hac),
    ← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |v| / 2) ?_).trans
  · rw [abs_of_nonneg (sub_nonneg.mpr hac)]
    linarith [cut_length (v := v) (b := b) ha]
  · rw [uIoc_of_le hac]
    exact fun t ht => by rw [Real.norm_eq_abs]; exact phase_bound hu (ha.trans ht.1.le)

lemma tail_estimate (hu : 0 < u) (hj : 0 ≤ j) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hdy : ContinuousOn dy (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (hd : ∀ t ∈ Icc a b, |dy t| ≤ 2 * g u t) :
    |∫ t in cut v a b..b, wave u j v p y t| ≤ (3+j) / 2 := by
  obtain ⟨hac,hcb⟩ := cut_mem v hab
  rcases hcb.eq_or_lt with h|h
  · rw [h, integral_same, abs_zero]
    positivity
  obtain ⟨hv,ht⟩ := cut_before_end h
  have hc := ha.trans hac
  have hs := Icc_subset_Icc hac (le_refl b)
  have hg : g u (cut v a b) ≤ |v| / 2 := by
    have hr := (mul_le_mul_of_nonneg_right ht (g_pos hu hc).le).trans (tg_le hu hc)
    rw [one_div, inv_mul_le_iff₀ (abs_pos.mpr hv)] at hr
    linarith
  apply (oscillatory hu hj hc hcb hv (hy.mono hs) (hdy.mono hs)
    (fun t ht => hder t ⟨hac.trans_lt ht.1, ht.2⟩) (fun t ht => hd t (hs ht))).trans
  rw [div_le_iff₀ (abs_pos.mpr hv)]
  linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 3 + j by positivity)]

theorem peak_estimate (hu : 0 < u) (hj : 0 ≤ j) (ha : 0 ≤ a) (hab : a ≤ b)
    (hy : ContinuousOn y (Icc a b)) (hdy : ContinuousOn dy (Icc a b))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt y (dy t) t)
    (hd : ∀ t ∈ Icc a b, |dy t| ≤ 2 * g u t) :
    |(∫ t in a..b, wave u j v p y t) -
      cos p * ∫ t in a..cut v a b, amp u j y t| ≤ 2 * (1+j) := by
  obtain ⟨hac,hcb⟩ := cut_mem v hab
  have hw := wave_cont (j := j) (v := v) (p := p) hu ha hy
  have hl := (hw.mono (Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc
    (μ := volume) hac
  have hr := (hw.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) hcb
  rw [← integral_add_adjacent_intervals hl hr, add_sub_right_comm]
  apply (abs_add_le _ _).trans
  exact (add_le_add (early_estimate hu ha hab hy)
    (tail_estimate hu hj ha hab hy hdy hder hd)).trans (by linarith)

end Stability.Five

