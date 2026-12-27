import Stability.Section06.PeriodSegmentSeparation

/-! # The full passage on the unit interval -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open scoped ContDiff
open Filter Topology
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {l : p.Q ↪ ℕ} {M : ℝ}

namespace Connections
variable (c : Connections l R η M f) {z : Box}

def stretchTime : Box ≃L[ℝ] Box where
  toFun z := (14*z.1/12,z.2)
  invFun z := (12*z.1/14,z.2)
  left_inv z := by ext <;> simp; ring
  right_inv z := by ext <;> simp; ring
  map_add' z u := by ext <;> simp; ring
  map_smul' a z := by ext <;> simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def clock (z : Box) : Box := stretchTime z - (1/12,0)

theorem clock_eq (z : Box) : clock z = (14*z.1/12-1/12,z.2) := by simp [clock,stretchTime]

theorem clock_smooth : ContDiff ℝ ∞ clock :=
  stretchTime.contDiff.sub contDiff_const

theorem clock_regular (z : Box) : (fderiv ℝ clock z).IsInvertible :=
  ⟨stretchTime,by unfold clock; rw [(stretchTime.hasFDerivAt.sub_const _).fderiv]⟩

theorem clock_maps (hz : z ∈ Ioo (0:ℝ) 1 ×ˢ closure (port R η e)) :
    clock z ∈ track R η e := by
  rw [clock_eq]
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩

def passage (j : WireEdge p) := c.joined j ∘ clock

theorem passage_regular (hR : 1 < R) (j : WireEdge p)
    (hx : z.2 ∈ closure (port R η ((wireGraph p f).action j))) :
    ContDiffAt ℝ ∞ (c.passage j) z ∧ (fderiv ℝ (c.passage j) z).IsInvertible := by
  obtain ⟨hd,hr⟩ := c.joins (z := clock z) hR j (by rwa [clock_eq])
  refine ⟨hd.comp _ clock_smooth.contDiffAt,?_⟩
  rw [passage,fderiv_comp _ (hd.differentiableAt (by simp)) (clock_smooth.differentiable (by simp) z)]
  exact hr.comp (clock_regular z)

theorem departure (j : WireEdge p) {t : ℝ} (ht : t ≤ 1/56) (x : E) :
    c.passage j (t,x) = horizontal (siteCenter l j.src x) (14*t) := by
  rw [passage,Function.comp_apply,clock_eq,c.first j (by dsimp; linarith),c.go_eq]
  simp only [taper_first (by linarith : 14*t/12-1/12 ≤ -1/16),scaled,one_smul,add_sub_cancel]
  ring_nf

theorem arrival (j : WireEdge p) {t : ℝ} (ht : 55/56 ≤ t) (x : E) :
    c.passage j (t,x) = horizontal (siteCenter l j.dst (act R ((wireGraph p f).action j) x))
      (14*(t-1)) := by
  rw [passage,Function.comp_apply,clock_eq,c.last j (by dsimp; linarith),c.land_eq]
  simp only [taper_first (by linarith : 1-(14*t/12-1/12) ≤ -1/16),
    scaled,one_smul,add_sub_cancel]
  ring_nf

end Connections
end Stability.Period.Routing.Chart.Segment
