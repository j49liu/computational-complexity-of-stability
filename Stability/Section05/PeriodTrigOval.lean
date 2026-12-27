import Stability.Section05.PeriodInvariant
import Stability.Section05.PeriodReference

/-! # Doubled oval paths through the cuts

Use r = d sin θ, Y = -cos θ √(1 + sin² θ), with 4d⁴ = c.
This parametrization gives a positive smooth density for the
horizontal displacement over the entire doubled turn. -/
noncomputable section
namespace Stability.Period.Pull.Oval
open Real Extension Set

def S (t : ℝ) := sin (4*π*t)
def C (t : ℝ) := cos (4*π*t)
def L (t : ℝ) := √(1+S t^2)
def r (d t : ℝ) := d*S t
def y (t : ℝ) := -C t*L t
def density (t : ℝ) := 16*π / L t
def period := ∫ t in (0:ℝ)..1, density t

theorem L_pos (t : ℝ) : 0 < L t := by unfold L; positivity
theorem L_sq (t : ℝ) : L t^2 = 1 + S t^2 := Real.sq_sqrt (by positivity)
theorem C_sq (t : ℝ) : C t^2 = 1 - S t^2 := by
  unfold C S
  linarith [Real.sin_sq_add_cos_sq (4*π*t)]

theorem smooth (d t : ℝ) : ContDiffAt ℝ 2 (r d) t ∧ ContDiffAt ℝ 2 y t := by
  unfold r y L C S
  constructor <;> fun_prop (disch := positivity)

theorem density_pos (t : ℝ) : 0 < density t :=
  div_pos (by positivity) (L_pos _)

theorem continuous_density : Continuous density := by
  have h : Continuous L := by unfold L S; fun_prop
  unfold density
  fun_prop (disch := intro t; exact (L_pos t).ne')

theorem positive : 0 < period := intervalIntegral.integral_pos zero_lt_one
  continuous_density.continuousOn (fun t _ => (density_pos t).le)
  ⟨0,left_mem_Icc.mpr zero_le_one,density_pos _⟩

theorem sc (t : ℝ) : S (t+1) = S t ∧ C (t+1) = C t := by
  unfold S C
  rw [show 4*π*(t+1) = (4*π*t + 2*π) + 2*π by ring]
  simp

theorem shifted (s : ℝ) : (∫ t in (0:ℝ)..1, density (t+s)) = period := by
  have h : Function.Periodic density 1 := fun t => by simp [density,L,(sc t).1]
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ),h.intervalIntegral_add_eq s 0,
    zero_add]
  rfl

theorem der (d t : ℝ) :
    HasDerivAt (r d) (d*(4*π*C t)) t ∧ HasDerivAt y (8*π*S t^3/L t) t := by
  have hp : HasDerivAt (fun x : ℝ => 4*π*x) (4*π) t := by
    simpa using (hasDerivAt_id' t).const_mul (4*π)
  have hs : HasDerivAt S (4*π*C t) t := by convert! hp.sin using 1; unfold C; ring
  have hc : HasDerivAt C (-(4*π*S t)) t := by convert! hp.cos using 1; unfold S; ring
  have hl : HasDerivAt L (2*S t*(4*π*C t)/(2*L t)) t := by
    convert! ((hs.pow 2).const_add 1).sqrt (by change 1 + S t ^ 2 ≠ 0; positivity) using 1
    simp [L]
  refine ⟨hs.const_mul d,?_⟩
  convert! hc.neg.mul hl using 1
  simp only [Pi.neg_apply]
  have hn := (L_pos t).ne'
  field_simp
  rw [L_sq,C_sq]
  ring

variable {d c : ℝ} (hd : d ≠ 0) (hc : 4*d^4 = c)
include hd hc

theorem kval (t : ℝ) : r d t ^ 4/c = S t ^ 4/4 := by
  rw [← hc,r,mul_pow]
  field_simp

theorem equation (t : ℝ) : curve 0 1 (y t) (r d t ^ 4/c) := by
  rw [kval hd hc]
  unfold curve y
  rw [mul_pow,neg_sq,C_sq,L_sq]
  ring

theorem force (t : ℝ) :
    first (r d t) (r d t ^ 4/c) (y t) 0 1 (d*(4*π*C t)) (8*π*S t^3/L t) 0 0 =
      d * density t := by
  have ha := A_ne (equation hd hc t) (by norm_num)
  rw [first,div_eq_iff ha,kval hd hc]
  simp only [H,mul_zero,add_zero,zero_div,sub_zero,A,density,y,r]
  have hn := (L_pos t).ne'
  field_simp
  rw [L_sq,C_sq]
  ring

theorem branch (x : ℝ) (hx : |x/d| < 1) :
    ∃ s, r d s = x ∧ y s = Branch.Y (x^4/c) 0 1 := by
  let s := Real.arcsin (x/d)/(4*π)
  have he : 4*π*s = Real.arcsin (x/d) := by unfold s; field_simp
  have hr : r d s = x := by
    rw [r,S,he,Real.sin_arcsin (abs_lt.mp hx).1.le (abs_lt.mp hx).2.le,mul_div_cancel₀ _ hd]
  have hy : y s ≤ 0 := by
    rw [y,C,he,Real.cos_arcsin]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.sqrt_nonneg _)) (L_pos s).le
  have hh := equation hd hc s
  rw [hr] at hh
  refine ⟨s,hr,?_⟩
  unfold Branch.Y
  rw [show Branch.disc (x^4/c) 0 1 = y s^2 from Eq.symm hh,Real.sqrt_sq_eq_abs,
    abs_of_nonpos hy,neg_neg]

end Stability.Period.Pull.Oval
