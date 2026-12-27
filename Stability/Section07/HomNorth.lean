import Stability.Section07.HomTangent

/-! The northern parametrization and the differential of the chart. -/
noncomputable section
namespace Stability.Homogeneous
open Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

def north (z : U) := Columns.unit (embed z)

def last : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj w).comp (sep 2).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem last_north (z : U) : last (north z) = (radius (embed z))⁻¹ := by
  rw [north,Columns.unit,map_smul,smul_eq_mul,show last (embed z) = 1 from embed_w z,mul_one]

theorem north_unit (z : U) : radius (north z) = 1 :=
  normalized fun h => (section_pos z).ne' (by rw [h,radius_zero])

theorem point_north (z : U) : point (north z) = z :=
  (point_unit (by simp : vertical (embed z) ≠ 0)).trans (point_embed z)

theorem embed_diff : Differentiable ℝ embed := by
  have h : Differentiable ℝ (fun z : U => (Fin.snoc z (1:ℝ) : Fin 4 → ℝ)) := by
    apply differentiable_pi.mpr
    intro i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact differentiable_const _
    | cast i => simp; fun_prop
  exact (sep 2).toContinuousLinearEquiv.differentiable.comp h

theorem north_diff : Differentiable ℝ north := by
  have hd : Differentiable ℝ (fun z => radius (embed z)^2) := by
    have he := embed_diff
    simp only [radius_sq,coord]
    fun_prop
  have hs := hd.sqrt (fun z => (sq_pos_of_pos (section_pos z)).ne')
  simp only [Real.sqrt_sq (section_pos _).le] at hs
  exact (hs.inv (fun z => (section_pos z).ne')).smul embed_diff

theorem embed_line (z p : U) :
    HasDerivAt (fun t : ℝ => embed (z + t • p)) (inclusion p) 0 := by
  have he (t : ℝ) : embed (z+t • p) = embed z + t • inclusion p := by
    apply (sep 2).symm.injective
    rw [map_add,map_smul,embed,embed,inclusion]
    simp only [LinearIsometryEquiv.symm_apply_apply]
    funext i
    induction i using Fin.lastCases <;> simp only [Pi.add_apply,Pi.smul_apply,
      Fin.snoc_last,Fin.snoc_castSucc,smul_eq_mul,mul_zero,add_zero]
  simp_rw [he]
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (inclusion p)).const_add (embed z)

end Stability.Homogeneous
