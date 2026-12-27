import Stability.Section06.PeriodSegmentEmbedding

/-! # Orientation of the wire charts

On each starting collar the longitudinal and transverse coordinates
give determinant 14. At fixed transverse coordinates the determinant
varies continuously in time and never vanishes, even on the boundary
of a port. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Set Topology Stack Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

private def rows (ι : Box → U) (z : Box) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fderiv ℝ ι z (1,0), fderiv ℝ ι z (0,![1,0]), fderiv ℝ ι z (0,![0,1])]

def jac (ι : Box → U) (z : Box) :=
  Matrix.det ![fderiv ℝ ι z (1,0), fderiv ℝ ι z (0,![1,0]), fderiv ℝ ι z (0,![0,1])]

private theorem jac_eq (ι : Box → U) (z : Box) : jac ι z = Matrix.det (rows ι z) := rfl

variable {ι : Box → U} {z : Box}

theorem jac_ne_zero (h : (fderiv ℝ ι z).IsInvertible) : jac ι z ≠ 0 := by
  rw [jac_eq,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit,Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  let L := fderiv ℝ ι z
  change g 0 • L (1,0) + g 1 • L (0,![1,0]) + g 2 • L (0,![0,1]) = 0 at hg
  have he : g 0 • ((1,0) : Box) + g 1 • ((0,![1,0]) : Box) +
      g 2 • ((0,![0,1]) : Box) = 0 := by
    apply h.injective
    simpa only [L,map_add,map_smul,map_zero] using hg
  intro i
  fin_cases i
  · simpa using congrArg Prod.fst he
  · simpa using congrArg (fun w : Box => w.2 0) he
  · simpa using congrArg (fun w : Box => w.2 1) he

theorem jac_continuousAt (h : ContDiffAt ℝ ∞ ι z) : ContinuousAt (jac ι) z := by
  have hc (w : Box) (i : Fin 3) : ContinuousAt (fun u => fderiv ℝ ι u w i) z :=
    (continuous_apply i).continuousAt.comp
      ((h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const)
  rw [show jac ι = fun w => Matrix.det (rows ι w) from funext (jac_eq ι)]
  simp_rw [Matrix.det_fin_three]
  simp [rows]
  fun_prop

namespace WireEmbedding
variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
    (v : WireEmbedding p f R η) (j : WireEdge p)

private def starter : Box →L[ℝ] U :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ![w.2 0,w.2 1,14*w.1]
      map_add' := by
        intro x y
        funext i
        fin_cases i <;> simp [mul_add]
      map_smul' := by
        intro r x
        funext i
        fin_cases i <;> simp [mul_left_comm] }

theorem jac_start (x : E) : jac (v.embed j) (0,x) = 14 := by
  let a : U := ![(v.label j.src : ℝ),0,0]
  have he : v.embed j =ᶠ[𝓝 ((0,x) : Box)] fun z => a + starter z := by
    have ht : ∀ᶠ z : Box in 𝓝 (0,x), z.1 ≤ 1/56 :=
      continuousAt_fst.eventually (ge_mem_nhds (show (0:ℝ) < 1/56 by norm_num))
    filter_upwards [ht] with z hz
    rw [v.start j z.1 hz z.2]
    funext i
    fin_cases i <;> simp [horizontal,siteCenter,a,starter]
  have hd : fderiv ℝ (v.embed j) (0,x) = starter :=
    he.fderiv_eq.trans (starter.hasFDerivAt.const_add a).fderiv
  rw [jac_eq,Matrix.det_fin_three]
  norm_num [rows,hd,starter]

theorem positive (z : Box) (hz : z.2 ∈ closure (port R η ((wireGraph p f).action j))) :
    0 < jac (v.embed j) z := by
  let d (t : ℝ) := jac (v.embed j) (t,z.2)
  have hc : Continuous d := continuous_iff_continuousAt.mpr fun t =>
    (jac_continuousAt (v.smooth j (t,z.2) hz)).comp (f:=fun s => (s,z.2)) (by fun_prop)
  have h₀ : 0 ≤ d 0 := by rw [show d 0 = 14 from v.jac_start j _]; norm_num
  by_contra! h
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ z.1) (mem_univ 0)
    hc.continuousOn (show 0 ∈ Icc (d z.1) (d 0) from ⟨h,h₀⟩)
  exact jac_ne_zero (v.regular j (t,z.2) hz) ht

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
