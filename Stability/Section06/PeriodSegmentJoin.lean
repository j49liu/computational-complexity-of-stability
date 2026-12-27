import Stability.Section06.PeriodSegmentTaper

/-! # Attaching the two tapered collars

The parameter of the central connection runs from zero to one. Each
arm adds one twelfth of that interval. The formulas agree on open
collars, including for transverse arguments outside the port. -/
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


def go (j : WireEdge p) :=
  arm (siteCenter l j.src 0) c.δ (focus R ((wireGraph p f).action j))

def land (j : WireEdge p) :=
  lowerArm (siteCenter l j.dst 0) c.δ (focus R (reverse ((wireGraph p f).action j)))
    R ((wireGraph p f).action j)

theorem translate (i : p.Q) (x : E) : siteCenter l i 0 + x = siteCenter l i x := by
  funext k
  fin_cases k <;> simp [siteCenter]

def joined (j : WireEdge p) (z : Box) : U :=
  if z.1 ≤ 0 then c.go j z else if 1 ≤ z.1 then c.land j z else c.embed j z

theorem go_eq (j : WireEdge p) (z : Box) : c.go j z =
    horizontal (siteCenter l j.src (scaled (taper c.δ z.1) (focus R ((wireGraph p f).action j))
      z.2)) (1+z.1*12) := by rw [go,arm,translate]

theorem land_eq (j : WireEdge p) (z : Box) : c.land j z =
    horizontal (siteCenter l j.dst (scaled (taper c.δ (1-z.1))
      (focus R (reverse ((wireGraph p f).action j))) (act R ((wireGraph p f).action j) z.2)))
      (-1+(z.1-1)*12) := by rw [land,lowerArm,translate]

theorem first (j : WireEdge p) (hz : z.1 ≤ 0) : c.joined j z = c.go j z := ite_eq_left hz

theorem last (j : WireEdge p) (hz : 1 ≤ z.1) : c.joined j z = c.land j z := by
  rw [joined,ite_eq_right (by linarith : ¬z.1 ≤ 0),ite_eq_left hz]

theorem middle (j : WireEdge p) (hz : z.1 ∈ Ioo (0:ℝ) 1) : c.joined j z = c.embed j z := by
  rw [joined,ite_eq_right hz.1.not_ge,ite_eq_right hz.2.not_ge]

theorem near_first (j : WireEdge p) (hz : z.1 ≤ 0) : c.joined j =ᶠ[𝓝 z] c.go j := by
  filter_upwards [(continuousAt_fst (p := z)).eventually
    (gt_mem_nhds (hz.trans_lt c.small.1))] with u hu
  change u.1 < c.δ at hu
  rcases le_or_gt u.1 0 with h|h
  · exact c.first j h
  rw [c.middle j ⟨h,by linarith [c.small.2]⟩,c.go_eq,taper_last (by linarith : -1/24 ≤ u.1)]
  simpa only [sub_zero] using c.initial j u.1 ⟨by linarith,hu.le⟩ u.2

theorem near_last (j : WireEdge p) (hz : 1 ≤ z.1) : c.joined j =ᶠ[𝓝 z] c.land j := by
  filter_upwards [(continuousAt_fst (p := z)).eventually
    (lt_mem_nhds (show 1-c.δ < z.1 by linarith [c.small.1]))] with u hu
  change 1-c.δ < u.1 at hu
  rcases le_or_gt 1 u.1 with h|h
  · exact c.last j h
  rw [c.middle j ⟨by linarith [c.small.2],h⟩,c.land_eq,taper_last (by linarith : -1/24 ≤ 1-u.1)]
  exact c.terminal j u.1 ⟨hu.le,by linarith [c.small.1]⟩ u.2

theorem inner_mem (j : WireEdge p) (hm : z.1 ∈ Ioo (0:ℝ) 1)
    (hx : z.2 ∈ closure (port R η ((wireGraph p f).action j))) :
    z ∈ extended R η c.δ ((wireGraph p f).action j) :=
  ⟨⟨by linarith [hm.1,c.small.1],by linarith [hm.2,c.small.1]⟩,hx⟩

theorem joins (hR : 1 < R) (j : WireEdge p)
    (hx : z.2 ∈ closure (port R η ((wireGraph p f).action j))) :
    ContDiffAt ℝ ∞ (c.joined j) z ∧ (fderiv ℝ (c.joined j) z).IsInvertible := by
  rcases le_or_gt z.1 0 with h|h
  · have he := c.near_first j h
    rw [he.fderiv_eq]
    exact ⟨(arm_smooth ..).contDiffAt.congr_of_eventuallyEq he,arm_regular c.small.1 z⟩
  rcases le_or_gt 1 z.1 with k|k
  · have he := c.near_last j k
    rw [he.fderiv_eq]
    exact ⟨(lowerArm_smooth ..).contDiffAt.congr_of_eventuallyEq he,lowerArm_regular c.small.1 hR z⟩
  have he : c.joined j =ᶠ[𝓝 z] c.embed j := by
    filter_upwards [(continuousAt_fst (p := z)).eventually (Ioo_mem_nhds h k)] with u hu
    exact c.middle j hu
  have hz := c.inner_mem j ⟨h,k⟩ hx
  rw [he.fderiv_eq]
  exact ⟨(c.smooth _ _ hz).congr_of_eventuallyEq he,c.regular _ _ hz⟩

end Connections
end Stability.Period.Routing.Chart.Segment
