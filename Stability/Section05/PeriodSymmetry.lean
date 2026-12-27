import Stability.Section05.PeriodRectangle

/-! # Reflection and the two diagonal entries of the real rectangle -/
noncomputable section
namespace Stability.Period.Pole
open Set
open scoped Matrix.Norms.Operator

def H : M := !![1,0;0,-1]

theorem reflected_coeff (v z : ℂ) :
    (-v) • coefficient (-z) * H = H * (v • coefficient z) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H,coefficient,numerator,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem reflected_closed : closed (-1) * H = H * closed 1 := by
  have hc {e : ℂ} (he : e^2 = 1) : ContinuousOn (pull (inner e) (innerV e)) Picard.I :=
    (inner_arc e).pull (fun t ht => by
      simpa [blend] using no_pole he 0 (left_mem_Icc.mpr zero_le_one) t ht)
  rw [← small_to_large (e := -1) (by norm_num),← small_to_large (e := 1) (by norm_num)]
  apply mon_gauge (G := fun _ => H) (G' := fun _ => 0) (hc (by norm_num)) (hc (by norm_num))
    (fun t _ => hasDerivAt_const t _)
  intro t _
  rw [zero_add,pull,pull,show inner (-1) t = -inner 1 t by simp [inner]; ring,
    show innerV (-1) t = -innerV 1 t by simp [innerV],reflected_coeff]

theorem rectangle_reflection : rectangle 0 0 = rectangle 1 1 := by
  let J := closed (-1) * closed 1
  have hi : H * H = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H,Matrix.mul_apply,Fin.sum_univ_two]
  have hn : H * J * H = closed 1 * closed (-1) := by
    have h : H * closed (-1) = closed 1 * H := by
      rw [← mul_one (closed (-1)),← hi,← mul_assoc (closed (-1)),reflected_closed,
        ← mul_assoc,← mul_assoc,hi,one_mul]
    unfold J
    rw [← mul_assoc,h,mul_assoc (closed 1) H,← reflected_closed]
    simp only [mul_assoc,hi,mul_one]
  have ht : J 0 0 = -J 1 1 := eq_neg_of_add_eq_zero_left
    ((Matrix.trace_fin_two J).symm.trans closed_trace)
  rw [rectangle_value,← hn]
  change (-(J * (H * J * H))) 0 0 = (-(J * (H * J * H))) 1 1
  simp only [Matrix.neg_apply,Matrix.mul_apply,Fin.sum_univ_two,ht]
  simp [H]
  ring

theorem rectangle_entries :
    rectangle 0 0 = 3 ∧ rectangle 1 1 = 3 ∧ rectangle 0 1 * rectangle 1 0 = 8 := by
  have ht := rectangle_trace
  have hd := rectangle_det
  rw [Matrix.trace_fin_two,rectangle_reflection] at ht
  have h : rectangle 1 1 = 3 := by linear_combination ht/2
  rw [Matrix.det_fin_two,rectangle_reflection,h] at hd
  exact ⟨rectangle_reflection.trans h,h,by linear_combination -hd⟩

end Stability.Period.Pole
