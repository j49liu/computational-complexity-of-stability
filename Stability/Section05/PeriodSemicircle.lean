import Stability.Section05.PeriodContour

/-! # The two semicircles closed by their real radii

Linear interpolation from the circle centred at a finite pole to a
semicircle of radius two keeps the argument fixed. The intermediate
radius is exactly two when the argument points towards the pole. -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def phase (t : ℝ) := Complex.exp (((π*t:ℝ):ℂ)*Complex.I)
def outer (e : ℂ) (t : ℝ) := 2*e*phase t
def outerV (e : ℂ) (t : ℝ) := ((π:ℂ)*Complex.I) * outer e t
def inner (e : ℂ) (t : ℝ) := e*Complex.I + (-(e*Complex.I))*circle 1 t
def innerV (e : ℂ) (t : ℝ) := turn * ((-(e*Complex.I))*circle 1 t)
def outRay (e : ℂ) (t : ℝ) : ℂ := 2*e*t
def inRay (e : ℂ) (t : ℝ) : ℂ := 2*e*(t-1)
def speed (e : ℂ) (_ : ℝ) := 2*e

theorem phase_sq (t : ℝ) : phase t ^ 2 = circle 1 t := by
  rw [phase,pow_two,← Complex.exp_add,circle]
  push_cast
  rw [one_mul]
  congr 1
  ring

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem inner_eq (e : ℂ) (t : ℝ) :
    inner e t = ((2 * sin (π*t):ℝ):ℂ) * e * phase t := by
  have he := Complex.exp_ofReal_mul_I (π*t)
  have hc : phase t = (Real.cos (π*t):ℂ) + (Real.sin (π*t):ℂ)*Complex.I := he
  have h : (Real.sin (π*t):ℂ)^2 + (Real.cos (π*t):ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (π*t)
  rw [inner,← phase_sq,hc]
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat]
  linear_combination -e*Complex.I * h +
    (-e*Complex.I*(Real.sin (π*t):ℂ)^2 - 2*e*(Real.sin (π*t):ℂ)*(Real.cos (π*t):ℂ)) *
      Complex.I_sq

theorem no_pole {e : ℂ} (he : e^2 = 1) (s : ℝ) (hs : s ∈ Picard.I)
    (t : ℝ) (ht : t ∈ Picard.I) :
    1 + blend (inner e t) (outer e t) s ^ 2 ≠ 0 := by
  let r := 2 * ((1-s)*sin (π*t) + s)
  have h : blend (inner e t) (outer e t) s = (r:ℂ)*e*phase t := by
    rw [blend,inner_eq,outer]
    unfold r
    push_cast
    ring
  have hp : 0 ≤ sin (π*t) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le ht.1) (mul_le_of_le_one_right pi_pos.le ht.2)
  have hr : 0 ≤ r := by
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hp) hs.1)
  rw [h,mul_pow,mul_pow,he,mul_one,← mul_pow]
  intro hz
  have hr' := norm_root (eq_neg_of_add_eq_zero_right hz)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,phase_norm,mul_one] at hr'
  rw [hr',Complex.ofReal_one,one_mul] at hz
  have hh := (eq_neg_of_add_eq_zero_right hz).trans Complex.I_sq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h₁|h₁ <;>
    have hv := congrArg Complex.im h₁ <;>
    simp only [phase,Complex.exp_ofReal_mul_I_im,Complex.neg_im,Complex.I_im] at hv <;>
    unfold r at hr' <;> rw [hv] at hr' <;> linarith

theorem inner_arc (e : ℂ) : Arc (inner e) (innerV e) := by
  constructor
  · intro t
    convert! ((circle_deriv 1 t).const_mul (-(e*Complex.I))).const_add (e*Complex.I) using 1
    unfold innerV
    ring
  exact continuous_const.mul (continuous_const.mul
    (continuous_iff_continuousAt.mpr (fun t => (circle_deriv 1 t).continuousAt)))

theorem outer_arc (e : ℂ) : Arc (outer e) (outerV e) := by
  constructor
  · intro t
    convert! (((hasDerivAt_id' t).const_mul π).ofReal_comp.mul_const
      Complex.I).cexp.const_mul (2*e) using 1
    unfold outerV outer phase
    push_cast
    ring
  unfold outerV outer phase
  fun_prop

theorem in_arc (e : ℂ) : Arc (inRay e) (speed e) := by
  refine ⟨fun t => ?_, continuous_const⟩
  convert! (((hasDerivAt_id' t).ofReal_comp).sub_const 1).const_mul (2*e) using 1
  simp [speed]

theorem out_arc (e : ℂ) : Arc (outRay e) (speed e) := by
  refine ⟨fun t => ?_, continuous_const⟩
  convert! (hasDerivAt_id' t).ofReal_comp.const_mul (2*e) using 1
  simp [speed]

theorem zero_arc : Arc (fun _ => 0) (fun _ => 0) :=
  ⟨fun t => hasDerivAt_const t 0,continuous_const⟩

theorem real_safe {e : ℂ} (he : e^2 = 1) (t : ℝ) : 1 + (e * t)^2 ≠ 0 := by
  rw [mul_pow,he,one_mul]
  exact_mod_cast (by positivity : 1+t^2 ≠ 0)

theorem in_safe {e : ℂ} (he : e^2 = 1) (s t : ℝ) :
    1 + blend 0 (inRay e t) s ^ 2 ≠ 0 := by
  convert! real_safe he (s*2*(t-1)) using 3
  unfold blend inRay
  push_cast
  ring

theorem out_safe {e : ℂ} (he : e^2 = 1) (s t : ℝ) :
    1 + blend 0 (outRay e t) s ^ 2 ≠ 0 := by
  convert! real_safe he (s*2*t) using 3
  unfold blend outRay
  push_cast
  ring

end Stability.Period.Pole
