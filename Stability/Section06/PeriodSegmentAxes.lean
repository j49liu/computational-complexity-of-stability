import Stability.Section06.PeriodTubePull
import Stability.Section06.PeriodChartFrame

/-! # The two transverse directions of a passage

At fixed longitudinal time every nearby pair has the same transport
prefix. The first physical axis varies the right stack and the second
varies the left stack. In this order the longitudinal form evaluates
to one on the first vector of the positively oriented frame. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Routing.Cross
open Stability.Period.Routing.Chart.Tube (Box)
variable {p : U → Z} {a : Actions} {X Y : U → ℝ}
variable {ι : Box → U} {z : Box} {L₀ : List (ℝ → Law)}

def Prefix (a : Actions) (p : U → Z) (X Y : U → ℝ) (ι : Box → U)
    (z : Box) (L₀ : List (ℝ → Law)) : Prop :=
  ∀ᶠ w in 𝓝 z, w.1 = z.1 → p (ι w) = p (ι z) ∧
    Law.Piecewise L₀ (a.code (w.2 1) (w.2 0)) (X (ι w),Y (ι w))

theorem Prefix.slice (h : Prefix a p X Y ι z L₀) (hd : DifferentiableAt ℝ ι z)
    (u v : ℝ) : Stability.Period.Routing.Chart.Slice a p X Y (ι z)
      (fderiv ℝ ι z (0,![v,u])) L₀ (z.2 1) (z.2 0) u v := by
  let Y₀ : Box := (0,![v,u])
  let γ (t : ℝ) := z + t • Y₀
  have hz : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ Y₀ 0 := by
    simpa [γ] using! ((hasDerivAt_id' (0:ℝ)).smul_const Y₀).const_add z
  have hi : HasFDerivAt ι (fderiv ℝ ι z) (γ 0) := by rw [hz]; exact hd.hasFDerivAt
  refine ⟨ι ∘ γ,congrArg ι hz,hi.comp_hasDerivAt _ hγ,?_⟩
  unfold Prefix at h
  rw [← hz] at h
  have he := hγ.continuousAt.eventually h
  filter_upwards [he] with t ht
  have ht' := ht (by simp [γ,Y₀])
  rw [hz] at ht'
  refine ⟨ht'.1,?_⟩
  simpa [γ,Y₀,mul_comm] using ht'.2

theorem Prefix.frame (h : Prefix a p X Y ι z L₀) (hr : ∀ l ∈ L₀, Law.Regular l)
    (hd : DifferentiableAt ℝ ι z) (hi : (fderiv ℝ ι z).IsInvertible)
    (hp : 0 < Matrix.det ![fderiv ℝ ι z (1,0), fderiv ℝ ι z (0,![1,0]),
      fderiv ℝ ι z (0,![0,1])]) : Frame a p X Y (ι z) (Tube.longitudinal ι z) := by
  have hl (y : Box) : Tube.longitudinal ι z (fderiv ℝ ι z y) = y.1 := by
    change ((fderiv ℝ ι z).inverse (fderiv ℝ ι z y)).1 = _
    rw [hi.inverse_apply_eq.mpr rfl]
  refine ⟨_,_,_,L₀,_,_,hp,?_,hl _,hl _,hr,h.slice hd 0 1,h.slice hd 1 0⟩
  rw [hl]
  exact zero_lt_one

end Stability.Period.Routing.Chart.Segment
