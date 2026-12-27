import Stability.Section05.PeriodSubdivision
import Stability.Section05.PeriodRectangle

/-! # Trace of the dilation circle -/
noncomputable section
namespace Stability.Period.Surface
open Set Pole
open scoped Matrix.Norms.Operator

theorem edgeX (a b v : ℝ) :
    pull conn (line (a,v) (b,v)) = fun t : ℝ =>
      ((b:ℂ)-a) • horizontal v ((1-(t:ℂ))*a+t*b) := by
  funext t
  rw [pull,conn_apply]
  simp [line,lerp,← Complex.coe_smul]
  congr 2
  ring

theorem edgeY (u a b : ℝ) :
    pull conn (line (u,a) (u,b)) = fun t : ℝ =>
      ((b:ℂ)-a) • vertical u ((1-(t:ℂ))*a+t*b) := by
  funext t
  rw [pull,conn_apply]
  simp [line,lerp,← Complex.coe_smul]
  congr 2
  ring

def axis (a e : ℂ) (t : ℝ) := (-2*a) • horizontal (2*e) (straight a t)

theorem first_axis (a e : ℝ) :
    pull conn (line (a,2*e) (0,2*e)) = firstHalf (axis a e) := by
  rw [edgeX]
  funext t
  rw [firstHalf,axis,straight,← Complex.coe_smul,smul_smul]
  push_cast
  congr 1
  · ring
  congr 1
  ring

theorem last_axis (a e : ℝ) :
    pull conn (line (0,2*e) (-a,2*e)) = lastHalf (axis a e) := by
  rw [edgeX]
  funext t
  rw [lastHalf,axis,straight,← Complex.coe_smul,smul_smul]
  push_cast
  congr 1
  · ring
  congr 1
  ring

theorem outgoing (a e : ℝ) :
    pull conn (line (a,0) (a,2*e)) = Pole.side a (outRay e) (speed e) := by
  rw [edgeY]
  funext t
  simp [Pole.side,outRay,speed,mul_comm,mul_left_comm]

theorem incoming (a e : ℝ) :
    pull conn (line (a,-(2*e)) (a,0)) = Pole.side a (inRay e) (speed e) := by
  rw [edgeY]
  funext t
  simp [Pole.side,inRay,speed]
  congr 2
  ring

theorem axis_cont {a e : ℂ} (ha : a^2 = 1) (he : e^2 = 1) :
    ContinuousOn (axis a e) Picard.I := by
  intro t ht
  have h := blend_safe he ha 0 (left_mem_Icc.mpr zero_le_one) t ht
  simp [blend] at h
  exact ((h.continuousAt.comp (f := straight a) (straight_arc a).path.continuousAt).const_smul
    (-2*a)).continuousWithinAt

def segment (k : ℕ) := mon (pull conn (side k))

theorem top : segment 0 * segment 7 = across (-1) 1 := by
  have h₀ : pull conn (side 0) = lastHalf (axis (-1) 1) := by
    simpa [side,vertex] using last_axis (-1) 1
  have h₇ : pull conn (side 7) = firstHalf (axis (-1) 1) := by
    simpa [side,vertex] using first_axis (-1) 1
  rw [segment,segment,h₀,h₇,halves (axis_cont (by norm_num) (by norm_num))]
  rfl

theorem bottom : segment 4 * segment 3 = across 1 (-1) := by
  have h₃ : pull conn (side 3) = firstHalf (axis 1 (-1)) := by
    simpa [side,vertex] using first_axis 1 (-1)
  have h₄ : pull conn (side 4) = lastHalf (axis 1 (-1)) := by
    simpa [side,vertex] using last_axis 1 (-1)
  rw [segment,segment,h₄,h₃,halves (axis_cont (by norm_num) (by norm_num))]
  rfl

theorem upper : segment 1 * (segment 0 * segment 7) * segment 6 = threeSides (-1) 1 := by
  have h₁ : pull conn (side 1) = Pole.side 1 (inRay (-1)) (speed (-1)) := by
    simpa [side,vertex] using incoming 1 (-1)
  have h₆ : pull conn (side 6) = Pole.side (-1) (outRay 1) (speed 1) := by
    simpa [side,vertex] using outgoing (-1) 1
  rw [top,segment,segment,h₁,h₆,threeSides,neg_neg,mul_assoc]

theorem lower : segment 5 * (segment 4 * segment 3) * segment 2 = threeSides 1 (-1) := by
  have h₅ : pull conn (side 5) = Pole.side (-1) (inRay 1) (speed 1) := by
    simpa [side,vertex] using incoming (-1) 1
  have h₂ : pull conn (side 2) = Pole.side 1 (outRay (-1)) (speed (-1)) := by
    simpa [side,vertex] using outgoing 1 (-1)
  rw [bottom,segment,segment,h₅,h₂,threeSides,neg_neg,mul_assoc]

theorem circle_trace : (mon (pull conn unit)).trace = 6 := by
  rw [unit_trace,← rectangle_trace,rectangle,← upper,← lower]
  change (chain segment 8).trace = _
  let K := segment 7 * segment 6 * segment 5 * segment 4 * segment 3 * segment 2
  have h : chain segment 8 = K * (segment 1 * segment 0) := by
    simp only [K,chain,mul_one,mul_assoc]
  rw [h,Matrix.trace_mul_comm]
  simp only [K,mul_assoc]

end Stability.Period.Surface
