import Mathlib

/-! # Quantitative estimates for a turn on the logarithmic cover

The real coordinate u on the cover is the logarithm of the radius.
The angle v is measured from the negative real ray in either direction.
In these coordinates the ray estimate has an exponential majorant,
while the arc estimate has a Gaussian majorant. -/
noncomputable section
namespace Stability.Slit
open Real Set MeasureTheory

structure Small (p q : ℝ) : Prop where
  pos : 0 < p
  label : q = 1 / (1+p)
  small : q < 1/1000

def strength (q : ℝ) := (q*(1-q))^2

def height (p q u v : ℝ) := p*u + strength q * exp (-u) * cos v

variable {p q u t v a : ℝ}

theorem Small.qpos (h : Small p q) : 0 < q := by rw [h.label]; have := h.pos; positivity
theorem Small.qle (h : Small p q) : q ≤ 1 := by linarith [h.small]
theorem Small.ple (h : Small p q) : p < 1/q := by
  rw [h.label,one_div_one_div]
  linarith

theorem Small.disk (h : Small p q) (hu : exp u ≤ 4*q^4) : exp u ≤ 1 := by
  have := h.qpos
  have h₁ := pow_le_pow_left₀ this.le h.small.le 4
  linarith

theorem Small.high (h : Small p q) (hu : exp u ≤ 4*q^4) :
    1 / (5*q^2) ≤ strength q * exp (-u) := by
  have hq := h.qpos
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (exp_pos _),one_mul]
  have hb : 4/5 ≤ (1-q)^2 := by nlinarith [h.small]
  refine hu.trans ?_
  unfold strength
  nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ 5*q^4 by positivity)]

theorem Small.ray (h : Small p q) (hu : exp u ≤ 4*q^4) (ht : t ≤ u) :
    height p q u 0 - height p q t 0 ≤ (t-u) / (6*q^2) := by
  have hq := h.qpos
  have hp : p + 1/(6*q^2) ≤ strength q * exp (-u) := by
    apply le_trans _ (h.high hu)
    have h' := h.ple
    refine le_trans (add_le_add_left h'.le _) ?_
    field_simp
    linarith [h.small]
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (u-t))
    (show 0 ≤ strength q * exp (-u) from mul_nonneg (sq_nonneg _) (exp_pos _).le)
  rw [mul_assoc _ _ (exp (u-t)),← exp_add,show -u + (u-t) = -t by ring] at he
  simp only [height,cos_zero,mul_one]
  have hmul := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr ht)
  rw [show (t-u)/(6*q^2) = -(1/(6*q^2))*(u-t) by ring]
  linarith

theorem cosine_gap (hv : 0 ≤ v) (ha : a ≤ π) (hl : v ≤ a) :
    (a-v)^2 / 5 ≤ cos v - cos a := by
  have h₁ : sin ((a-v)/2) ≤ sin ((a+v)/2) := by
    rcases le_total ((a+v)/2) (π/2) with h|h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h (by linarith)
    rw [← sin_pi_sub ((a+v)/2)]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have h₂ := sin_nonneg_of_nonneg_of_le_pi (x := (a-v)/2) (by linarith) (by linarith [pi_pos])
  have h₃ := cos_le_one_sub_mul_cos_sq (x := a-v) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h₄ : 1/5 ≤ 2/π^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_d2,pi_pos]
  rw [cos_sub_cos,show v+a=a+v by ring,show (v-a)/2 = -((a-v)/2) by ring,sin_neg]
  have he := sin_sq_eq_half_sub ((a-v)/2)
  rw [show 2*((a-v)/2) = a-v by ring] at he
  linarith [mul_le_mul_of_nonneg_right h₁ h₂,
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg (a-v))]

theorem Small.arc (h : Small p q) (hu : exp u ≤ 4*q^4)
    (hv : 0 ≤ v) (ha : a ≤ π) (hl : v ≤ a) :
    height p q u a - height p q u v ≤ -(1/(25*q^2)) * (a-v)^2 := by
  have hq := h.qpos
  have h₁ := cosine_gap hv ha hl
  have h₂ := mul_le_mul (h.high hu) h₁ (by positivity)
    (mul_nonneg (sq_nonneg _) (exp_pos _).le)
  have he : 1/(5*q^2) * ((a-v)^2 / 5) = 1/(25*q^2) * (a-v)^2 := by ring
  rw [he] at h₂
  unfold height
  linarith

theorem ray_integral (hq : 0 < q) (_ht : t ≤ u) :
    (∫ v in t..u, 2 * exp ((v-u)/(6*q^2))) ≤ 12*q^2 := by
  let f (v : ℝ) := 12*q^2 * exp ((v-u)/(6*q^2))
  have hd (v : ℝ) : HasDerivAt f (2 * exp ((v-u)/(6*q^2))) v := by
    convert ((((hasDerivAt_id' v).sub_const u).div_const (6*q^2)).exp.const_mul
      (12*q^2)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun v _ => hd v)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold f
  rw [sub_self,zero_div,exp_zero,mul_one]
  exact sub_le_self _ (by positivity)

theorem arc_integral (hq : 0 < q) (ha : 0 ≤ a) :
    (∫ v in (0:ℝ)..a, 2 * exp (-(1/(25*q^2)) * (a-v)^2)) ≤ 9*q := by
  let b := 1/(25*q^2)
  have hb : 0 < b := by unfold b; positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x => exp (-b*x^2)) a,sub_self,sub_zero,
    intervalIntegral.integral_of_le ha]
  have hm : (∫ x in Ioc (0:ℝ) a, exp (-b*x^2)) ≤ ∫ x in Ioi (0:ℝ), exp (-b*x^2) :=
    setIntegral_mono_set (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr hb)
      (Filter.Eventually.of_forall (fun _ => (exp_pos _).le))
      (Filter.Eventually.of_forall (fun _ h => h.1))
  rw [integral_gaussian_Ioi] at hm
  refine (mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  unfold b
  rw [div_div_eq_mul_div,div_one]
  linarith [sq_nonneg q,mul_le_mul_of_nonneg_right pi_lt_d2.le (sq_nonneg q)]

end Stability.Slit
