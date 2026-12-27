import Stability.Section07.HomNorth

/-! Projection cancels the radial term in the quotient. Conversely,
the normalized northern section pushes the chart field to that projection. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

def push (x : E) (p : U) := project x (vertical x • Lift.inclusion p)

theorem push_deriv {t : ℝ} {p : U} {s : ℝ} (hu : radius (y t) = 1)
    (hw : vertical (y t) ≠ 0) (hy : HasDerivAt y (s • push (y t) p) t) :
    HasDerivAt (fun t => point (y t)) (s • p) t := by
  have hc (i) := (coord_deriv (hy.hasDerivWithinAt (s := univ)) i).hasDerivAt (by simp)
  apply hasDerivAt_pi.mpr
  intro i
  refine ((hc i.castSucc).div (hc w) hw).congr_deriv ?_
  rw [push,Radial.project,hu,div_one,one_smul]
  simp only [coord,map_smul,map_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [show (sep 2).symm (Lift.inclusion p) i.castSucc = p i from inclusion_coord p i,
    show (sep 2).symm (Lift.inclusion p) w = 0 from inclusion_w p]
  change (sep 2).symm (y t) w ≠ 0 at hw
  unfold vertical coord
  field_simp
  ring

theorem dot_mul (a b : ℝ) (x y : E) :
    Radial.dot (a • x) (b • y) = a*b*Radial.dot x y := by
  simp only [Radial.dot,coord,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem north_push (z p : U) : fderiv ℝ north z p = push (north z) p := by
  let y := fun t : ℝ => embed (z + t • p)
  have h₀ : y 0 = embed z := by simp [y]
  have hd : HasDerivAt y (Lift.inclusion p) 0 := embed_line _ _
  have h := section_pos z
  have hs := (sq_deriv (hd.hasDerivWithinAt (s := univ))).hasDerivAt (by simp)
  have hr := hs.sqrt (by rw [h₀]; exact (sq_pos_of_pos h).ne')
  have eh (t : ℝ) : √(radius (y t)^2) = radius (y t) := sqrt_sq (sqrt_nonneg _)
  simp only [eh] at hr
  have hi := (hr.inv (by rw [h₀]; exact h.ne')).fun_smul hd
  have hline : HasDerivAt (fun t : ℝ => z + t • p) p 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const p).const_add z
  have hn := (north_diff z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  refine hn.unique ?_
  simp only [Pi.inv_apply,h₀] at hi
  rw [push,Radial.project,north_unit,one_smul,div_one,show vertical (north z) = _ from last_north z,
    north,Columns.unit,dot_mul,smul_smul,sub_eq_add_neg,← neg_smul]
  convert hi using 1
  congr 2
  field_simp

end Stability.Homogeneous
