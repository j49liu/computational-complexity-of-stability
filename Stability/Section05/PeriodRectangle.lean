import Stability.Section05.PeriodSides

/-! # The trace of the real rectangle

The base point is (1,0). First descend to (1,-2), cross to (-1,-2)
and ascend to (-1,0). Complete the loop by central symmetry. These
are real segments. Complex paths enter only in the proof of the
gauge identity for the horizontal crossings. -/
noncomputable section
namespace Stability.Period.Pole
open Set
open scoped Matrix.Norms.Operator

def threeSides (a e : ℂ) :=
  mon (side (-a) (inRay (-e)) (speed (-e))) *
    (across a e * mon (side a (outRay e) (speed e)))

def rectangle := threeSides (-1) 1 * threeSides 1 (-1)

theorem threeSides_gauge {a e g : ℂ} (hg : g ≠ 0) (hu : a = (g⁻¹)^2)
    (ha : a^2 = 1) (he : e^2 = 1) :
    threeSides a e * D g = D (g*Complex.I) * (closed (-e) * closed e) := by
  have h₁ := side_gauge hg hu ha (out_arc e)
    (fun t _ => by simpa [blend] using out_safe he 1 t)
  have hu' : -a = ((g*Complex.I)⁻¹)^2 := by
    rw [mul_inv,mul_pow,← hu,inv_pow,Complex.I_sq,inv_neg,inv_one,mul_neg,mul_one]
  have he' : (-e)^2 = 1 := by rw [neg_sq,he]
  have h₂ := side_gauge (mul_ne_zero hg Complex.I_ne_zero) hu'
    (by rw [neg_sq,ha]) (in_arc (-e)) (fun t _ => by simpa [blend] using in_safe he' 1 t)
  unfold threeSides
  rw [mul_assoc,mul_assoc,h₁,← mul_assoc (across a e),across_gauge hg hu ha he,
    ← mul_assoc,← mul_assoc,h₂,closed_pair he]
  unfold back along
  simp only [mul_assoc]

theorem rectangle_value :
    rectangle = -((closed (-1) * closed 1) * (closed 1 * closed (-1))) := by
  have hi : (-1:ℂ) = (Complex.I⁻¹)^2 := by rw [inv_pow,Complex.I_sq,inv_neg,inv_one]
  have h₁ := threeSides_gauge (a := 1) (e := -1) (g := 1) one_ne_zero
    (by simp) (by simp) (by simp)
  have h₂ := threeSides_gauge (e := 1) Complex.I_ne_zero hi (by simp) (by simp)
  rw [D_unit,mul_one,one_mul,neg_neg] at h₁
  rw [← sq,Complex.I_sq,D_neg,neg_one_mul] at h₂
  rw [rectangle,h₁,← mul_assoc,h₂,neg_mul]

theorem rectangle_trace : rectangle.trace = 6 := by
  rw [rectangle_value,Matrix.trace_neg,product_trace,neg_neg]

theorem rectangle_det : rectangle.det = 1 := by
  have h₁ := (closed_invariants (e := 1) (by norm_num)).2
  have h₂ := (closed_invariants (e := -1) (by norm_num)).2
  rw [rectangle_value,Matrix.det_neg]
  simp [Matrix.det_mul,h₁,h₂]

end Stability.Period.Pole
