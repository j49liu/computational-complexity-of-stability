import Stability.AppendixC.SlitMonodromy

/-! # Separation of the two solutions on the negative ray

Reflection gives a derivative which is small far to the right on a
vertical segment of height 2π. The twist then forces the reflected
sum to tend to zero there. Integrating its positive real derivative
over a fixed interval gives the lower bound on the shift. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate

variable {p q u x : ℝ} {F J K : ℂ → ℂ}

theorem Small.strength_le (h : Small p q) : strength q ≤ 1/1000 := by
  have h₁ : 0 ≤ q*(1-q) := mul_nonneg h.qpos.le (sub_nonneg.mpr h.qle)
  have h₂ : q*(1-q) ≤ 1/1000 := by nlinarith [h.small]
  unfold strength
  nlinarith

theorem E_bound (h : Small p q) (hx : 0 ≤ x) (θ : ℝ) :
    ‖E p q (logPoint x θ)‖ ≤ exp (1 + -p*x) := by
  rw [E,Complex.norm_exp,exp_le_exp,Complex.sub_re,neg_mul,Complex.neg_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,
    Complex.neg_im,logPoint_im,logPoint_re,Real.cos_neg]
  have he : exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₁ := mul_le_of_le_one_right (show 0 ≤ strength q from sq_nonneg _) he
  have h₂ := mul_le_mul_of_nonneg_left (neg_one_le_cos θ)
    (show 0 ≤ strength q * exp (-x) from mul_nonneg (sq_nonneg _) (exp_pos _).le)
  linarith [h.strength_le]

theorem logPoint_deriv (x θ : ℝ) : HasDerivAt (logPoint x) I θ := by
  simpa only [logPoint,Complex.ofReal_one,one_mul] using!
    ((hasDerivAt_id' θ).ofReal_comp.mul_const I).const_add (x:ℂ)

theorem reflected_bound (h : Small p q) (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (ht : Twisted p K) (hx : 0 ≤ x) :
    ‖1 - rotation p‖ * ‖R p K x‖ ≤ 2 * exp (1 + -p*x) * (2*π) := by
  have hd := fun θ => (R_deriv hK hr _).comp θ (logPoint_deriv x θ)
  have hb : ∀ θ : ℝ, ‖2 * E p q (logPoint x θ) * ((1-q:ℝ):ℂ) * I‖ ≤
      2 * exp (1 + -p*x) := by
    intro θ
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.qle)]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [h.qpos])).trans
      (mul_le_mul_of_nonneg_left (E_bound h hx θ) (by norm_num))
  have hm := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := 0) (b := 2*π) (f := R p K ∘ logPoint x)
    (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ _ => hb θ) (2*π)
    (right_mem_Icc.mpr (by positivity))
  have he : logPoint x (2*π) = (x:ℂ)+period := by simp [logPoint,period]
  rw [Function.comp_apply,Function.comp_apply,he,show logPoint x 0 = (x:ℂ) by simp [logPoint],
    sub_zero,← one_mul ‖_ - _‖,← rotation_unit p,← norm_mul,mul_sub,
    R_twist ht _] at hm
  rw [← norm_mul,sub_mul,one_mul]
  simpa only [rotation_unit] using hm

def slope (p q x : ℝ) := 2 * exp (-p*x - strength q * exp (-x)) * (1-q)

theorem real_deriv (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (R p K t).re) (slope p q x) x := by
  have he : 2 * E p q x * ((1-q:ℝ):ℂ) = (slope p q x:ℂ) := by
    unfold E slope
    push_cast
    rfl
  simpa only [he,Complex.ofReal_re] using (R_deriv hK hr x).real_of_complex

theorem right_bound (h : Small p q) (hp : ∀ n : ℤ, p ≠ n)
    (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (ht : Twisted p K) :
    (R p K 0).re ≤ 0 := by
  have hm := monotone_of_hasDerivAt_nonneg (real_deriv hK hr)
    (fun x => mul_nonneg (by positivity) (sub_nonneg.mpr h.qle))
  have he : Tendsto (fun x : ℝ => exp (1 + -p*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos h.pos)))
  have hn : 0 < ‖1 - rotation p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (Ne.symm (rotation_ne hp)))
  apply nonpos_of_mul_nonpos_right _ hn
  have he' := (he.const_mul 2).mul_const (2*π)
  rw [mul_zero,zero_mul] at he'
  refine le_of_tendsto_of_tendsto tendsto_const_nhds he' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hn.le) (reflected_bound h hK hr ht ht')
  simpa only [Complex.ofReal_zero] using (hm ht').trans (Complex.re_le_norm _)

theorem slope_bound (h : Small p q) (hx : x ∈ Ioo (-(1/2:ℝ)) 0) :
    3/2 ≤ slope p q x := by
  have h₁ : exp (-x) ≤ 3 :=
    (exp_le_exp.mpr (by linarith [hx.1] : -x ≤ 1)).trans exp_one_lt_three.le
  have h₂ := mul_le_mul h.strength_le h₁ (exp_pos _).le (by norm_num)
  have h₃ : 0 ≤ -p*x := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h.pos.le) hx.2.le
  have h₄ : 9/10 ≤ exp (-p*x-strength q*exp (-x)) := by
    linarith [add_one_le_exp (-p*x-strength q*exp (-x))]
  have h₅ := mul_le_mul h₄ (show 9/10 ≤ 1-q by linarith [h.small])
    (by norm_num) (exp_pos _).le
  unfold slope
  linarith

theorem left_bound (h : Small p q) (hp : ∀ n : ℤ, p ≠ n)
    (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (ht : Twisted p K) (hx : x ≤ -(1/2:ℝ)) :
    (R p K x).re ≤ -(3/4:ℝ) := by
  have hd := real_deriv hK hr
  have hm := monotone_of_hasDerivAt_nonneg hd
    (fun t => mul_nonneg (by positivity) (sub_nonneg.mpr h.qle))
  apply (hm hx).trans
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope _ _
    (show -(1/2:ℝ) < 0 by norm_num)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
  rw [Complex.ofReal_zero] at hc'
  dsimp only
  rw [show (0:ℝ) - -(1/2) = 1/2 by norm_num,div_div_eq_mul_div,div_one] at hc'
  linarith [right_bound h hp hK hr ht,slope_bound h hc]

theorem phase_unit (p : ℝ) : ‖phase p‖ = 1 := by
  rw [phase,half,← mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

theorem K_large (h : Small p q) (hp : ∀ n : ℤ, p ≠ n)
    (hK : ∀ w, HasDerivAt K (kernel p q F w) w)
    (hr : ∀ z, F (conj z) = conj (F z)) (ht : Twisted p K) (hu : exp u ≤ 4*q^4) :
    3/8 ≤ ‖K (ray u)‖ := by
  have hul : u ≤ -(1/2:ℝ) := by
    have hpw := pow_le_pow_left₀ h.qpos.le h.small.le 4
    linarith [add_one_le_exp u]
  have hm := left_bound h hp hK hr ht hul
  have hr' : (R p K u).re = 2 * (G p K u).re := by
    rw [R,Complex.conj_ofReal,Complex.add_conj,Complex.ofReal_re]
  have h₁ := (abs_le.mp (Complex.abs_re_le_norm (G p K u))).1
  rw [hr'] at hm
  rw [G,norm_mul,phase_unit,one_mul] at h₁
  change 3/8 ≤ ‖K ((u:ℂ)+half)‖
  unfold G at hm
  linarith

theorem H_logPoint (p q u θ : ℝ) :
    ‖H p q (logPoint u θ)‖ = (exp u)^p * exp (strength q * (-cos θ) / exp u) := by
  rw [H,Complex.norm_exp,exponent,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,Complex.neg_im,
    logPoint_im,logPoint_re,cos_neg,exp_neg,rpow_def_of_pos (exp_pos _),log_exp,
    ← exp_add,div_eq_mul_inv]
  congr 1
  ring

theorem H_large (h : Small p q) (hu : exp u = 4*q^4) : 1 ≤ ‖H p q (ray u)‖ := by
  have hq := h.qpos
  have h₁ : q^4/5 ≤ exp u := by rw [hu]; linarith [show 0 ≤ q^4 by positivity]
  have h₂ : 1/(10*q^2) ≤ strength q / exp u := by
    apply le_trans _ (show 1/(5*q^2) ≤ strength q / exp u by
      rw [div_eq_mul_inv (strength q),← exp_neg]; exact h.high hu.le)
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  change 1 ≤ ‖H p q (logPoint u π)‖
  rw [H_logPoint,cos_pi,neg_neg,mul_one]
  exact (one_le_exp_iff.mpr (by positivity)).trans
    (sector_growth h.qpos h.small h₁ h.pos.le h.ple.le h₂)

theorem separation (h : Small p q) (hp : ∀ n : ℤ, p ≠ n)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) (hr : ∀ z, F (conj z) = conj (F z))
    (hb : ∀ u, exp u ≤ 4*q^4 → ‖H p q (ray u) * J (ray u)‖ ≤ 12*q^2)
    {D : ℂ} (ht : Twisted p (fun w => J w + D)) : 1/4 ≤ ‖D‖ := by
  have hq := h.qpos
  let u := log (4*q^4)
  have hu : exp u = 4*q^4 := exp_log (by positivity)
  have h₁ := K_large h hp (fun w => (hJ w).add_const D) hr ht hu.le
  have h₂ := hb u hu.le
  rw [norm_mul] at h₂
  have h₃ := (le_mul_of_one_le_left (norm_nonneg _) (H_large h hu)).trans h₂
  have h₄ := h₁.trans (norm_add_le _ _)
  nlinarith [h.small]

end Stability.Slit
