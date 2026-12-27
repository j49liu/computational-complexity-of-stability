import Stability.Section05.PeriodSemicircle

/-! # Based loops in the upper and lower half-planes -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def semi (e : ℂ) := mon (pull (outer e) (outerV e))
def along (e : ℂ) := mon (pull (outRay e) (speed e))
def back (e : ℂ) := mon (pull (inRay e) (speed e))
def closed (e : ℂ) := back e * (semi e * along e)

theorem small_to_large {e : ℂ} (he : e ^ 2 = 1) :
    mon (pull (inner e) (innerV e)) = closed e := by
  have h₀ := zero_arc.interpolate_linked (out_arc e) (fun s _ t _ => out_safe he s t)
  have h₁ := (inner_arc e).interpolate_linked (outer_arc e) (no_pole he)
  have h₂ := zero_arc.interpolate_linked (in_arc e) (fun s _ t _ => in_safe he s t)
  have a : inner e 0 = 0 := by simp [inner,circle_zero]
  have b : inner e 1 = 0 := by simp [inner,circle_one]
  have c : outer e 0 = outRay e 1 := by simp [outer,outRay,phase]
  have d : outer e 1 = inRay e 0 := by simp [outer,inRay,phase,Complex.exp_pi_mul_I]
  rw [a,b,c,d] at h₁
  rw [show outRay e 0 = 0 by simp [outRay],edge_self] at h₀
  rw [show inRay e 1 = 0 by simp [inRay],edge_self] at h₂
  have h := (h₂.comp (h₁.comp h₀)).fixed
  have hz : pull (fun _ => 0) (fun _ => 0) = fun _ => 0 := by funext t; simp [pull]
  simp only [interpolate_zero,interpolate_one,hz,mon_zero,mul_one,one_mul] at h
  exact h

theorem pole_sign {e : ℂ} (he : e ^ 2 = 1) : (e*Complex.I)^2 = -1 := by
  rw [mul_pow,he,one_mul,Complex.I_sq]

theorem inner_coefficient {e : ℂ} (he : e ^ 2 = 1) :
    pull (inner e) (innerV e) =
      angular (fun w => atFinite (e*Complex.I) (-(e*Complex.I)*w)) 1 := by
  funext t
  have h : -(e*Complex.I) * circle 1 t ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_mul,norm_neg,norm_root (pole_sign he),radius zero_lt_one]
    norm_num
  rw [angular,← finite_extension (pole_sign he) h,smul_smul]
  rfl

theorem closed_invariants {e : ℂ} (he : e ^ 2 = 1) :
    (closed e).trace = 2 ∧ (closed e).det = 1 := by
  rw [← small_to_large he,inner_coefficient he]
  have hz := pole_sign he
  have hc : ‖-(e*Complex.I)‖ = 1 := by rw [norm_neg,norm_root hz]
  apply rotated_finite hz hc
  apply fundamental_solves
  rw [← inner_coefficient he]
  apply (inner_arc e).pull
  intro t ht
  simpa [blend] using no_pole he 0 (left_mem_Icc.mpr zero_le_one) t ht

end Stability.Period.Pole
