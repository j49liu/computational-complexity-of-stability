import Stability.AppendixC.SlitBounds

/-! # Integrating factors on the logarithmic cover

In the coordinate w with ζ = exp w the right hand side of the
variation-of-constants formula is entire. We take a single global
primitive and later choose its additive constant on the negative ray. -/
noncomputable section
namespace Stability.Slit
open Real Set
open Complex (I)

def chart (u σ v : ℝ) : ℂ := u + ((π + σ*v:ℝ):ℂ) * I
def ray (u : ℝ) : ℂ := (u:ℂ) + (π:ℂ) * I
def exponent (p q : ℝ) (w : ℂ) := (p:ℂ) * w - (strength q:ℂ) * Complex.exp (-w)
def H (p q : ℝ) (w : ℂ) := Complex.exp (exponent p q w)
def forcing (q : ℝ) (F : ℂ → ℂ) (w : ℂ) :=
  ((1-q : ℝ):ℂ) * (1 - I * F (Complex.exp w))
def kernel (p q : ℝ) (F : ℂ → ℂ) (w : ℂ) :=
  Complex.exp (-exponent p q w) * forcing q F w

variable {p q u a v t σ : ℝ} {F J : ℂ → ℂ}

theorem primitive (p q : ℝ) (hF : Differentiable ℂ F) :
    ∃ J : ℂ → ℂ, ∀ w, HasDerivAt J (kernel p q F w) w := by
  have hd : Differentiable ℂ (kernel p q F) := by
    unfold kernel exponent forcing
    fun_prop
  obtain ⟨J,hJ⟩ := hd.isExactOn_univ
  exact ⟨J,fun w => hJ w (mem_univ _)⟩

theorem kernel_cont (p q : ℝ) (hF : Differentiable ℂ F) : Continuous (kernel p q F) := by
  have hc := hF.continuous
  unfold kernel exponent forcing
  fun_prop

theorem H_deriv (p q : ℝ) (w : ℂ) :
    HasDerivAt (H p q) (H p q w * (p + (strength q:ℂ) * Complex.exp (-w))) w := by
  have hd := (((hasDerivAt_id' w).const_mul (p:ℂ)).sub
    ((hasDerivAt_id' w).neg.cexp.const_mul (strength q:ℂ))).cexp
  simpa only [H,exponent,mul_one,mul_neg_one,mul_neg,sub_neg_eq_add] using! hd

theorem solution (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) (w : ℂ) :
    HasDerivAt (fun z => H p q z * J z)
      ((p + (strength q:ℂ)*Complex.exp (-w)) * (H p q w * J w) + forcing q F w) w := by
  convert (H_deriv p q w).mul (hJ w) using 1
  have he : H p q w * kernel p q F w = forcing q F w := by
    rw [H,kernel,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  rw [he]
  ring

@[simp] theorem chart_zero (u σ : ℝ) : chart u σ 0 = ray u := by simp [chart,ray]

@[simp] theorem chart_re (u σ v : ℝ) : (chart u σ v).re = u := by simp [chart]
@[simp] theorem chart_im (u σ v : ℝ) : (chart u σ v).im = π + σ*v := by simp [chart]

theorem chart_deriv (u σ v : ℝ) : HasDerivAt (chart u σ) ((σ:ℂ)*I) v := by
  have h := ((((hasDerivAt_id' v).const_mul σ).const_add π).ofReal_comp.mul_const I).const_add
    (u:ℂ)
  simpa only [chart,mul_one] using! h

theorem ray_deriv (u : ℝ) : HasDerivAt ray 1 u := by
  simpa only [ray,Complex.ofReal_one] using!
    ((hasDerivAt_id' u).ofReal_comp.add_const ((π:ℂ)*I))

theorem exponent_re (hs : σ = 1 ∨ σ = -1) :
    (exponent p q (chart u σ v)).re = height p q u v := by
  have hcos : cos (-(π + σ*v)) = -cos v := by
    rw [cos_neg,cos_add,cos_pi,sin_pi]
    rcases hs with rfl|rfl <;> simp
  simp only [exponent,Complex.sub_re,Complex.re_ofReal_mul,Complex.exp_re,Complex.neg_re,
    Complex.neg_im,chart_re,chart_im,hcos,height]
  ring

theorem H_norm (hs : σ = 1 ∨ σ = -1) :
    ‖H p q (chart u σ v)‖ = exp (height p q u v) := by
  rw [H,Complex.norm_exp,exponent_re hs]

theorem H_ray (p q u : ℝ) : ‖H p q (ray u)‖ = exp (height p q u 0) := by
  simpa only [chart_zero] using
    (H_norm (p := p) (q := q) (u := u) (v := 0) (σ := 1) (Or.inl rfl))

theorem kernel_bound (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hu : exp u ≤ 4*q^4) (hs : σ = 1 ∨ σ = -1) :
    ‖kernel p q F (chart u σ v)‖ ≤ exp (-height p q u v) * 2 := by
  rw [kernel,norm_mul,Complex.norm_exp,Complex.neg_re,exponent_re hs]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have hz : ‖Complex.exp (chart u σ v)‖ ≤ 1 := by
    rw [Complex.norm_exp,chart_re]
    exact h.disk hu
  rw [forcing,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.qle)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.qpos])).trans ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_I,one_mul]
  linarith [hF _ hz]

theorem ray_bound (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hu : exp u ≤ 4*q^4) (ht : t ≤ u) :
    ‖H p q (ray u) * kernel p q F (ray t)‖ ≤ 2 * exp ((t-u)/(6*q^2)) := by
  have hb := kernel_bound (v := 0) h hF ((exp_le_exp.mpr ht).trans hu)
    (σ := 1) (Or.inl rfl)
  rw [chart_zero] at hb
  rw [norm_mul,H_ray]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add,← sub_eq_add_neg,mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.ray hu ht)) (by norm_num)

theorem arc_bound (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hu : exp u ≤ 4*q^4) (hs : σ = 1 ∨ σ = -1)
    (ha : a ≤ π) (hv : v ∈ Icc 0 a) :
    ‖H p q (chart u σ a) * (kernel p q F (chart u σ v) * ((σ:ℂ)*I))‖ ≤
      2 * exp (-(1/(25*q^2)) * (a-v)^2) := by
  have hσ : ‖(σ:ℂ) * I‖ = 1 := by rcases hs with rfl|rfl <;> simp
  rw [norm_mul,norm_mul,hσ,mul_one,H_norm hs]
  refine (mul_le_mul_of_nonneg_left (kernel_bound h hF hu hs) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← exp_add,← sub_eq_add_neg,mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.arc hu hv.1 ha hv.2)) (by norm_num)

end Stability.Slit
