import Stability.Section05.PeriodChains

/-! # The large circles about both poles

The coordinate at infinity reverses the two semicircles. Its trace
therefore computes the trace of their product. The connecting paths
are real radii traversed in opposite directions. -/
noncomputable section
namespace Stability.Period.Pole
open Set Real
open scoped Matrix.Norms.Operator

def poleAtInfinity := angular atInfinity (1/2)

theorem infinity_cont : ContinuousOn poleAtInfinity Picard.I :=
  angular_cont (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num) infinity_analytic

theorem infinity_zero : (mon poleAtInfinity).trace = 0 :=
  infinity_circle (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
    (fundamental_solves infinity_cont)

theorem invert_circle (t : ℝ) : (circle (1/2) (1-t))⁻¹ = circle 2 t := by
  rw [circle,mul_inv,← Complex.exp_neg,circle]
  push_cast
  rw [show -(2*(π:ℂ)*(1-t)*Complex.I) =
    -(2 * (π:ℂ) * Complex.I) + 2*(π:ℂ)*t*Complex.I by ring,
    Complex.exp_add,Complex.exp_neg,Complex.exp_two_pi_mul_I]
  norm_num

theorem infinity_reverse (t : ℝ) :
    rev poleAtInfinity t = (turn * circle 2 t) • coefficient (circle 2 t) := by
  let w := circle (1/2) (1-t)
  have hn : w ≠ 0 := norm_pos_iff.mp (by unfold w; rw [radius (by norm_num)]; norm_num)
  change -(turn • atInfinity w) = _
  rw [← infinity_extension hn,← invert_circle]
  change _ = (turn * w⁻¹) • coefficient w⁻¹
  rw [smul_smul,smul_smul,← neg_smul]
  congr 1
  field_simp

theorem first_circle (t : ℝ) : circle 2 (t/2) = outer 1 t := by
  rw [circle,outer,phase,show 2*π*(t/2) = π*t by ring]
  simp

theorem last_circle (t : ℝ) : circle 2 ((1+t)/2) = outer (-1) t := by
  rw [circle,outer,phase,show 2*π*((1+t)/2) = π + π*t by ring]
  push_cast
  rw [add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  ring

theorem half_coeff {e : ℂ} (s t : ℝ) (h : circle 2 s = outer e t) :
    (2:ℝ)⁻¹ • rev poleAtInfinity s = pull (outer e) (outerV e) t := by
  rw [infinity_reverse,h,pull,outerV,← Complex.coe_smul,smul_smul]
  congr 1
  unfold turn
  push_cast
  ring

theorem half_product : semi (-1) * semi 1 * mon poleAtInfinity = 1 := by
  have h₁ : firstHalf (rev poleAtInfinity) = pull (outer 1) (outerV 1) :=
    funext (fun t => half_coeff _ _ (first_circle t))
  have h₂ : lastHalf (rev poleAtInfinity) = pull (outer (-1)) (outerV (-1)) :=
    funext (fun t => half_coeff _ _ (last_circle t))
  unfold semi
  rw [← h₁,← h₂,halves (rev_cont infinity_cont),reversed infinity_cont]

theorem trace_of_inverse_zero {A B : M} (h : A * B = 1) (hb : B.trace = 0) :
    A.trace = 0 := by
  have h₁ : (A.trace • (1 : M) - A) * A = A.det • (1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h₂ : A.det • B = A.trace • (1 : M) - A := by
    calc
      _ = A.det • (1 : M) * B := by rw [smul_mul_assoc,one_mul]
      _ = _ := by rw [← h₁,mul_assoc,h,mul_one]
  apply_fun Matrix.trace at h₂
  rw [Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,hb,smul_zero,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul] at h₂
  push_cast at h₂
  linear_combination -h₂

theorem closed_trace : (closed (-1) * closed 1).trace = 0 := by
  rw [closed_pair (e := 1) (by norm_num),Matrix.trace_mul_cycle,mul_assoc]
  have hc : along 1 * back (-1) = 1 := mul_eq_one_comm.mp (ray_cancel (by norm_num))
  rw [← mul_assoc,hc,one_mul]
  exact trace_of_inverse_zero half_product infinity_zero

theorem product_trace :
    ((closed (-1) * closed 1) * (closed 1 * closed (-1))).trace = -6 := by
  obtain ⟨h₁,d₁⟩ := closed_invariants (e := -1) (by norm_num)
  obtain ⟨h₂,d₂⟩ := closed_invariants (e := 1) (by norm_num)
  exact switched_trace _ _ h₁ h₂ d₁ d₂ closed_trace

end Stability.Period.Pole
