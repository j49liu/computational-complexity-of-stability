import Stability.Section06.PeriodSegmentCenters

/-! # Rescaling a fixed rectangle into an arbitrarily thin chart -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open scoped ContDiff
variable {δ ε : ℝ}

def shrink (δ : ℝ) (x : E) (z : Box) : Box := (z.1,δ • (z.2-x))

def zoom (hδ : 0 < δ) : Box ≃L[ℝ] Box where
  toFun z := (z.1,δ • z.2)
  invFun z := (z.1,δ⁻¹ • z.2)
  left_inv z := by simp [inv_smul_smul₀ hδ.ne']
  right_inv z := by simp [smul_inv_smul₀ hδ.ne']
  map_add' z u := by simp [smul_add]
  map_smul' c z := by simp [smul_comm δ c]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shrink_smooth (δ : ℝ) (x : E) : ContDiff ℝ ∞ (shrink δ x) := by
  unfold shrink
  fun_prop

theorem shrink_inj (hδ : 0 < δ) (x : E) : Function.Injective (shrink δ x) := by
  intro z w h
  exact sub_left_inj.mp ((zoom hδ).injective
    (show zoom hδ (z-(0,x)) = zoom hδ (w-(0,x)) by simpa [zoom,shrink] using h))

theorem shrink_regular (hδ : 0 < δ) (x : E) (z : Box) :
    (fderiv ℝ (shrink δ x) z).IsInvertible := by
  have he : shrink δ x = fun u => zoom hδ u - zoom hδ (0,x) := by
    funext u
    simp [zoom,shrink,smul_sub]
  exact ⟨zoom hδ,by rw [he,((zoom hδ).hasFDerivAt.sub_const _).fderiv]⟩

def extended (R η δ : ℝ) (e : Move b) :=
  Icc (-δ) (1+δ) ×ˢ closure (port R η e)

theorem Width.shrink_maps (h : Width b R η) (hδ : 0 < δ) (he : δ < ε) (e : Move b) :
    MapsTo (shrink δ (focus R e)) (extended R η δ e) (openTube ε) := by
  intro z hz
  refine ⟨⟨(neg_lt_neg he).trans_le hz.1.1,hz.1.2.trans_lt (by linarith)⟩,?_⟩
  have hs : closure (port R η e) ⊆ closedBall (0:E) (η/2) :=
    closure_minimal (fun _ hx => mem_closedBall_zero_iff.mpr hx.1.le) isClosed_closedBall
  have hv : ‖z.2-focus R e‖ ≤ 1 := by
    linarith [norm_sub_le z.2 (focus R e),h.focus_bound e,
      mem_closedBall_zero_iff.mp (hs hz.2),h.thin]
  apply mem_ball_zero_iff.mpr
  change ‖δ • (z.2-focus R e)‖ < ε
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  exact (mul_le_of_le_one_right hδ.le hv).trans_lt he

end Stability.Period.Routing.Chart.Segment
