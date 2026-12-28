import Stability.AppendixD.Clock.Remainder

/-! # A quantitative estimate for the oscillatory integrals over a turn

We charge each endpoint an interval of length 2r. The estimate allows
overlap of these intervals and requires no separation between them. -/

noncomputable section
namespace Stability.Isolation.Clock
open Set Real MeasureTheory intervalIntegral

def osc (k x : ℝ) := Complex.exp (↑(k*x) * Complex.I)

@[simp] theorem osc_norm (k x : ℝ) : ‖osc k x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem osc_add (k x y : ℝ) : osc k (x+y) = osc k x * osc k y := by
  simp only [osc,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem osc_lip (k x y : ℝ) : ‖osc k x - osc k y‖ ≤ |k| * |x-y| := by
  have h : osc k x - osc k y = (osc k (x-y) - 1) * osc k y := by
    rw [sub_mul,← osc_add,sub_add_cancel,one_mul]
  rw [h,norm_mul,osc_norm,mul_one,← abs_mul]
  unfold osc
  rw [mul_comm _ Complex.I,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

def sample (W p : ℝ → ℝ) (k t : ℝ) := (W t : ℂ) * osc k (p t)

@[simp] theorem sample_norm (W p : ℝ → ℝ) (k t : ℝ) : ‖sample W p k t‖ = |W t| := by
  simp [sample]

theorem sample_integrable {W p : ℝ → ℝ} {a b : ℝ} (hw : IntervalIntegrable W volume a b)
    (hp : Measurable p) (k : ℝ) : IntervalIntegrable (sample W p k) volume a b := by
  apply hw.mono_fun
  · have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable_restrict_uIoc
    exact hm.mul (show Measurable (fun t => osc k (p t)) by unfold osc; fun_prop).aestronglyMeasurable
  exact ae_of_all _ fun t => by simp

def moment (W p : ℝ → ℝ) (k : ℝ) := ∫ t in (0:ℝ)..2*π, sample W p k t

private def strip (r a t : ℝ) := (Ioo (a-r) (a+r)).indicator (fun _ => (1:ℝ)) t

private theorem strip_nonneg (r a t : ℝ) : 0 ≤ strip r a t :=
  indicator_nonneg (fun _ _ => zero_le_one) _

private theorem strip_integrable (r a : ℝ) : Integrable (strip r a) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact (continuous_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private theorem strip_integral {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ t in (0:ℝ)..2*π, strip r a t) ≤ 2*r := by
  rw [integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
  apply le_trans (integral_mono_measure Measure.restrict_le_self
    (ae_of_all _ (strip_nonneg _ _)) (strip_integrable _ _))
  unfold strip
  rw [integral_indicator_const _ measurableSet_Ioo,Real.volume_real_Ioo,
    smul_eq_mul,mul_one,max_eq_left (by linarith)]
  exact le_of_eq (by ring)

namespace Schedule
variable {ι : Type} [Fintype ι] (S : Schedule ι)

theorem measurable_ideal : Measurable S.ideal := by
  have h (i) : Measurable (S.crossed i) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  unfold ideal phase offset cotHalf
  fun_prop

private theorem compare {r B t : ℝ} {W : ℝ → ℝ} (k : ℝ) (h : S.Collar r)
    (ht : t ∈ Icc 0 (2*π)) (hw : |W t| ≤ B) :
    ‖sample W S.primitive k t - sample W S.ideal k t‖ ≤
      B * |k| * S.error * r + (2*B) * ∑ i, strip r (S.endpoint i) t := by
  have hb := (abs_nonneg _).trans hw
  have ha := S.error_nonneg
  have hr := h.pos
  by_cases hf : ∀ i, r ≤ |t-S.endpoint i|
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => strip_nonneg _ _ _))
    unfold sample
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans (mul_le_mul hw (osc_lip _ _ _) (by positivity) hb)
    rw [← mul_assoc,mul_assoc _ S.error]
    exact mul_le_mul_of_nonneg_left (S.phase_error h ht hf) (by positivity)
  push Not at hf
  obtain ⟨i,hi⟩ := hf
  have hi' : strip r (S.endpoint i) t = 1 := by
    rw [strip,indicator_of_mem]
    rw [abs_lt] at hi
    exact ⟨by linarith,by linarith⟩
  have hl := Finset.single_le_sum
    (f := fun i => strip r (S.endpoint i) t) (fun _ _ => strip_nonneg _ _ _) (Finset.mem_univ i)
  rw [hi'] at hl
  apply le_add_of_nonneg_of_le (by positivity)
  apply le_trans (norm_sub_le _ _)
  rw [sample_norm,sample_norm,← two_mul]
  exact (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_right (by positivity) hl)

theorem integral_error {r B : ℝ} {W : ℝ → ℝ} (k : ℝ) (h : S.Collar r)
    (hc : IntervalIntegrable W volume 0 (2*π)) (hw : ∀ t ∈ Icc 0 (2*π), |W t| ≤ B) :
    ‖moment W S.primitive k - moment W S.ideal k‖ ≤
      (2*π*|k| *S.error + 4*Fintype.card ι) * B * r := by
  have ht : 0 ≤ 2*π := by positivity
  have hb := (abs_nonneg _).trans (hw 0 (left_mem_Icc.mpr ht))
  let f i := strip r (S.endpoint i)
  have hi (i) (_ : i ∈ Finset.univ) : IntervalIntegrable (f i) volume 0 (2*π) :=
    (strip_integrable _ _).intervalIntegrable
  have hs : IntervalIntegrable (fun t => ∑ i, f i t) volume 0 (2*π) := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum _ hi
  have hl : (∫ t in (0:ℝ)..2*π, ∑ i, f i t) ≤ Fintype.card ι * (2*r) := by
    rw [integral_finsetSum hi]
    apply le_trans (Finset.sum_le_sum (fun i _ => strip_integral h.pos (S.endpoint i)))
    simp
  unfold moment
  rw [← integral_sub (sample_integrable hc S.continuous.measurable _)
    (sample_integrable hc S.measurable_ideal _)]
  apply le_trans (norm_integral_le_of_norm_le ht
    (ae_of_all _ fun t ht => S.compare k h (Ioc_subset_Icc_self ht) (hw t (Ioc_subset_Icc_self ht)))
    (intervalIntegrable_const.add (hs.const_mul _)))
  rw [integral_add intervalIntegrable_const (hs.const_mul _),intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,smul_eq_mul]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity)))
  exact le_of_eq (by ring)

end Schedule
end Stability.Isolation.Clock
