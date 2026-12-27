import Plane.ScoreDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Scalar comparison in the polynomial attraction construction. Along
angular time, s is the squared radius and q is the fixed label. -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology intervalIntegral

def rate (q H R s : ℝ) := -(H^2*q^2) + H^2*q*R*s - s^2

def score (H R : ℝ → ℝ) (t : ℝ) := H t ^ 2 * (R t - 2)

structure Track (q C : ℝ) (H R s : ℝ → ℝ) : Prop where
  label : 0 ≤ q
  size : 4 ≤ C
  hc : ContinuousOn H (Ici 0)
  rc : ContinuousOn R (Ici 0)
  weight : ∀ t, 0 ≤ t → H t ^ 2 ≤ 1
  reward : ∀ t, 0 ≤ t → R t ≤ C
  initial : 0 < s 0
  ode : ∀ t, 0 ≤ t → HasDerivWithinAt s (2 * s t * rate q (H t) (R t) (s t)) (Ici 0) t

variable {q C : ℝ} {H R s : ℝ → ℝ} {t : ℝ}

private theorem barrier {f g : ℝ → ℝ} {b : ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (hi : f 0 ≤ b) (hb : ∀ t, 0 ≤ t → f t = b → g t < 0) (ht : 0 ≤ t) : f t ≤ b :=
  image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => b) (B' := fun _ => 0) (b := t)
    (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1)) hi
    (fun _ => hasDerivAt_const _ _) (fun u hu => hb u hu.1) (right_mem_Icc.mpr ht)

private theorem rise {f g : ℝ → ℝ}
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (g t) (Ici 0) t)
    (hn : ∀ t, 0 ≤ t → 0 ≤ g t) (ht : 0 ≤ t) : f 0 ≤ f t :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
    (fun t ht => hn t (interior_subset ht)) (mem_Ici.mpr le_rfl) ht ht

def total (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

@[simp] theorem total_zero (f : ℝ → ℝ) : total f 0 = 0 := by simp [total]

theorem total_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (ht : 0 ≤ t) :
    HasDerivWithinAt (total f) (f t) (Ici 0) t := by
  let g (x : ℝ) := f (max x 0)
  have hg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    (fun _ => mem_Ici.mpr (le_max_right _ _))
  have he {x : ℝ} (hx : 0 ≤ x) : total f x = total g x := by
    apply integral_congr
    rw [uIcc_of_le hx]
    exact fun y hy => by simp [g,max_eq_left hy.1]
  have hd : HasDerivAt (total g) (g t) t :=
    integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  rw [show g t = f t by simp [g,max_eq_left ht]] at hd
  exact hd.hasDerivWithinAt.congr (fun _ h => he h) (he ht)

namespace Track

variable (h : Track q C H R s)
include h

theorem continuous : ContinuousOn s (Ici 0) := fun t ht => (h.ode t ht).continuousWithinAt

/-- The integrating factor excludes a first visit to zero. -/
theorem pos (ht : 0 ≤ t) : 0 < s t := by
  let f (u : ℝ) := -(2 * rate q (H u) (R u) (s u))
  have hf : ContinuousOn f (Ici 0) := by
    have := h.hc
    have := h.rc
    have := h.continuous
    unfold f rate
    fun_prop
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun u => s u * Real.exp (total f u)) 0 (Ici 0) u := by
    convert (h.ode u hu).fun_mul (total_deriv hf hu).exp using 1
    unfold f
    ring
  have hp := rise (g := fun _ => 0) hd (fun _ _ => le_rfl) ht
  exact pos_of_mul_pos_left ((mul_pos h.initial (Real.exp_pos _)).trans_le hp)
    (Real.exp_pos _).le

private theorem low (ht : 0 ≤ t) (hb : 2*C*s t ≤ q) :
    rate q (H t) (R t) (s t) ≤ -(s t ^ 2) := by
  have hx : R t * s t ≤ q := by
    have := h.label
    nlinarith [mul_le_mul_of_nonneg_right (h.reward _ ht) (h.pos ht).le]
  have hh := mul_le_mul_of_nonneg_left hx (mul_nonneg (sq_nonneg (H t)) h.label)
  unfold rate
  linarith

private theorem high (ht : 0 ≤ t) (hb : 2*C*q ≤ s t) :
    rate q (H t) (R t) (s t) ≤ -(s t ^ 2)/2 := by
  have hc : 0 ≤ C := by linarith [h.size]
  have hx : H t ^ 2 * R t ≤ C := by
    nlinarith [mul_le_mul_of_nonneg_left (h.reward _ ht) (sq_nonneg (H t)),
      mul_le_mul_of_nonneg_right (h.weight _ ht) hc]
  have py := mul_le_mul_of_nonneg_right hx (mul_nonneg h.label (h.pos ht).le)
  have zz := mul_le_mul_of_nonneg_right hb (h.pos ht).le
  unfold rate
  linarith [mul_nonneg (sq_nonneg (H t)) (sq_nonneg q)]


theorem trapped (hb : 2*C*s 0 ≤ q) (ht : 0 ≤ t) : s t ≤ s 0 := by
  apply barrier h.ode le_rfl _ ht
  intro u hu he
  have hp := h.pos hu
  exact mul_neg_of_pos_of_neg (by positivity)
    ((h.low hu (by rwa [he])).trans_lt (neg_neg_of_pos (sq_pos_of_pos hp)))

theorem capped (ht : 0 ≤ t) : s t ≤ max (s 0) (2*C*q) := by
  apply barrier h.ode (le_max_left _ _) _ ht
  intro u hu he
  have hp := h.pos hu
  exact mul_neg_of_pos_of_neg (by positivity)
    ((h.high hu (by rw [he]; exact le_max_right _ _)).trans_lt
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hp)) (by norm_num)))

theorem gain (ht : 0 ≤ t) : s t ≤ 4*C^2*s 0 := by
  have hc := h.size
  have hi : s 0 ≤ 4*C^2*s 0 := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 4*C^2 by nlinarith) h.initial.le
  by_cases hb : 2*C*s 0 ≤ q
  · exact (h.trapped hb ht).trans hi
  apply (h.capped ht).trans
  have hd := mul_le_mul_of_nonneg_left (le_of_not_ge hb) (show 0 ≤ 2*C by linarith)
  exact max_le hi (by linarith)

private theorem vanishing (hr : ∀ t, 0 ≤ t → rate q (H t) (R t) (s t) ≤ -(s t ^ 2)) :
    Tendsto s atTop (𝓝 0) := by
  have ha := Plane.Escape.anti_ray h.ode (fun t ht => mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (h.pos ht).le) ((hr t ht).trans (neg_nonpos.mpr (sq_nonneg _))))
  obtain ⟨L,hL,ht,hl⟩ := Plane.Escape.anti_limit ha (fun t ht => (h.pos ht).le)
  suffices L = 0 by rwa [this] at ht
  by_contra! hh
  have hp := lt_of_le_of_ne hL (Ne.symm hh)
  let A := 2*L^3
  have ha' : 0 < A := by unfold A; positivity
  have hd (t : ℝ) (ht : 0 ≤ t) := (h.ode t ht).fun_add
    (((hasDerivAt_id' t).const_mul A).hasDerivWithinAt (s := Ici 0))
  have hneg (t : ℝ) (ht : 0 ≤ t) : 2 * s t * rate q (H t) (R t) (s t) + A*1 ≤ 0 := by
    unfold A
    linarith [mul_le_mul_of_nonneg_left (hr t ht) (h.pos ht).le, pow_le_pow_left₀ hL (hl t ht) 3]
  have hmono := Plane.Escape.anti_ray hd hneg
  obtain ⟨t,ht,hlt⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((tendsto_id.const_mul_atTop ha').eventually (eventually_gt_atTop (s 0)))).exists
  have := hmono (mem_Ici.mpr le_rfl) ht ht
  change s 0 < A * t at hlt
  linarith [h.pos ht]

theorem small (hb : 2*C*s 0 ≤ q) : Tendsto s atTop (𝓝 0) := by
  have hc : 0 ≤ 2*C := by linarith [h.size]
  exact h.vanishing fun _ ht => h.low ht ((mul_le_mul_of_nonneg_left (h.trapped hb ht) hc).trans hb)

theorem degenerate (hb : q = 0 ∨ ∀ t, 0 ≤ t → H t = 0) : Tendsto s atTop (𝓝 0) := by
  apply h.vanishing
  intro u hu
  rcases hb with rfl | he
  · simp [rate]
  · simp [rate,he _ hu]

theorem persists (hq : 0 < q) (hi : q ≤ s 0) (hh : ∀ t, 0 ≤ t → H t = 1 ∧ 4 ≤ R t)
    (ht : 0 ≤ t) : q ≤ s t := by
  rw [← neg_le_neg_iff]
  refine barrier (f := fun u => -s u) (g := fun u => -(2*s u*rate q (H u) (R u) (s u)))
    (fun u hu => (h.ode u hu).neg) (neg_le_neg hi) ?_ ht
  intro u hu he
  rw [neg_neg_iff_pos,neg_inj.mp he,(hh u hu).1]
  refine mul_pos (by positivity) ?_
  unfold rate
  linarith [mul_le_mul_of_nonneg_right (hh u hu).2 (sq_nonneg q),sq_pos_of_pos hq]


theorem inverse_derivative (ht : 0 ≤ t) :
    -(2*q*score H R t) ≤ -(2*s t*rate q (H t) (R t) (s t)) / s t ^ 2 := by
  have hp := h.pos ht
  rw [le_div_iff₀ (sq_pos_of_pos hp)]
  unfold score rate
  linarith [mul_nonneg hp.le (mul_nonneg (sq_nonneg (H t)) (sq_nonneg (q - s t))),
    mul_nonneg hp.le (mul_nonneg (sub_nonneg.mpr (h.weight t ht)) (sq_nonneg (s t)))]

theorem continuous_score : ContinuousOn (score H R) (Ici 0) :=
  (h.hc.pow 2).mul (h.rc.sub continuousOn_const)

theorem inverse (ht : 0 ≤ t) :
    (s 0)⁻¹ - 2*q*total (score H R) t ≤ (s t)⁻¹ := by
  have hd (u : ℝ) (hu : 0 ≤ u) := ((h.ode u hu).inv (h.pos hu).ne').fun_add
    ((total_deriv h.continuous_score hu).const_mul (2*q))
  have hv := rise hd (fun u hu => by linarith [h.inverse_derivative hu]) ht
  simp only [Pi.inv_apply,total_zero] at hv
  linarith

theorem recurrent (hq : 0 < q) (ht : 0 ≤ t) (he : s t = s 0) :
    0 ≤ total (score H R) t := by
  have hi := h.inverse ht
  rw [he] at hi
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 2*q*total (score H R) t)
    (by positivity)

theorem diverging (hq : 0 < q) (hneg : Tendsto (total (score H R)) atTop atBot) :
    Tendsto s atTop (𝓝 0) := by
  have hh : Tendsto (fun t => (s t)⁻¹) atTop atTop := by
    have hh := tendsto_atTop_add_const_left _ (s 0)⁻¹
      ((tendsto_neg_atBot_atTop.comp hneg).const_mul_atTop (show 0 < 2*q by positivity))
    refine tendsto_atTop_mono' _ ?_ hh
    filter_upwards [eventually_ge_atTop 0] with u hu
    simpa only [sub_eq_add_neg,mul_neg,Function.comp_apply] using h.inverse hu
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp hh


theorem mean_negative (hq : 0 < q)
    (hm : limsup (fun t => total (score H R) t / t) atTop ≤ -3) :
    Tendsto s atTop (𝓝 0) := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun t => total (score H R) t / t) := by
    refine ⟨C,?_⟩
    change ∀ᶠ t : ℝ in atTop, total (score H R) t / t ≤ C
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hd (u : ℝ) (hu : 0 ≤ u) :=
      (((hasDerivAt_id' u).const_mul C).hasDerivWithinAt (s := Ici 0)).fun_sub
        (total_deriv h.continuous_score hu)
    have hh (u : ℝ) (hu : 0 ≤ u) : 0 ≤ C*1-score H R u := by
      unfold score
      linarith [mul_le_mul_of_nonneg_left (h.reward _ hu) (sq_nonneg (H u)),
        mul_le_mul_of_nonneg_right (h.weight _ hu) (show 0 ≤ C by linarith [h.size]),
        sq_nonneg (H u)]
    have hv := rise hd hh ht.le
    rw [div_le_iff₀ ht]
    simp only [total_zero] at hv
    linarith
  have hev := eventually_lt_of_limsup_lt (hm.trans_lt (by norm_num : (-3:ℝ) < -1)) hu
  apply h.diverging hq
  refine tendsto_atBot_mono' _ ?_ tendsto_neg_atTop_atBot
  filter_upwards [eventually_gt_atTop 0,hev] with t ht hh
  simpa using ((div_lt_iff₀ ht).mp hh).le

/-- Forward physical time as a function of angular time. -/
def clock (m : ℕ) (s : ℝ → ℝ) := total (fun t => (s t ^ m)⁻¹)

theorem clock_deriv (m : ℕ) (ht : 0 ≤ t) :
    HasDerivWithinAt (clock m s) (s t ^ m)⁻¹ (Ici 0) t :=
  total_deriv ((h.continuous.pow m).inv₀ (fun _ hu => (pow_pos (h.pos hu) m).ne')) ht

theorem clock_unbounded (m : ℕ) : Tendsto (clock m s) atTop atTop := by
  let a := ((4*C^2*s 0)^m)⁻¹
  have hp : 0 < a := inv_pos.mpr (pow_pos ((h.pos le_rfl).trans_le (h.gain le_rfl)) _)
  have hd (u : ℝ) (hu : 0 ≤ u) := (h.clock_deriv m hu).fun_sub
    (((hasDerivAt_id' u).const_mul a).hasDerivWithinAt (s := Ici 0))
  have hh (u : ℝ) (hu : 0 ≤ u) : 0 ≤ (s u ^ m)⁻¹ - a*1 := by
    rw [mul_one]
    apply sub_nonneg.mpr
    simpa only [a,one_div] using one_div_le_one_div_of_le (pow_pos (h.pos hu) m)
      (pow_le_pow_left₀ (h.pos hu).le (h.gain hu) m)
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hp)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hv := rise hd hh ht
  simpa only [clock,total_zero,mul_zero,sub_zero,sub_nonneg,id_eq] using hv


theorem no_return (hb : q = 0 ∨ ∀ t, 0 ≤ t → H t = 0) (ht : 0 < t) : s t < s 0 := by
  have hh (u : ℝ) (hu : 0 ≤ u) : 2*s u*rate q (H u) (R u) (s u) < 0 := by
    have hp := h.pos hu
    apply mul_neg_of_pos_of_neg (by positivity)
    have hr : rate q (H u) (R u) (s u) = -(s u ^ 2) := by
      rcases hb with rfl | he
      · simp [rate]
      · simp [rate,he _ hu]
    rw [hr]
    exact neg_neg_of_pos (sq_pos_of_pos hp)
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) h.continuous
    (fun u hu => (h.ode u (interior_subset hu)).mono interior_subset)
    (fun u hu => hh u (interior_subset hu)) (mem_Ici.mpr le_rfl) ht.le ht

theorem return_mean (ht : 0 < t) (he : s t = s 0) (hh : ∀ u, 0 ≤ u → H u = 1) :
    2 ≤ total R t / t := by
  have hq : 0 < q := h.label.lt_of_ne (fun hq =>
    (h.no_return (.inl hq.symm) ht).ne he)
  have hd (u : ℝ) (hu : 0 ≤ u) :=
    ((total_deriv h.rc hu).fun_sub
      (((hasDerivAt_id' u).const_mul 2).hasDerivWithinAt (s := Ici 0))).fun_sub
      (total_deriv h.continuous_score hu)
  have hv := rise hd (fun u hu => by simp [score,hh u hu]) ht.le
  simp only [total_zero] at hv
  exact (le_div_iff₀ ht).mpr (by linarith [h.recurrent hq ht.le he])

theorem persistent_not_tendsto (hq : 0 < q) (hi : q ≤ s 0)
    (hh : ∀ t, 0 ≤ t → H t = 1 ∧ 4 ≤ R t) :
    ¬ Tendsto s atTop (𝓝 0) := by
  intro hl
  obtain ⟨u,hu,hl'⟩ := ((eventually_ge_atTop 0).and (hl.eventually (gt_mem_nhds hq))).exists
  exact (h.persists hq hi hh hu).not_gt hl'

end Track

end Stability.Reward
