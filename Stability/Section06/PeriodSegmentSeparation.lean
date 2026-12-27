import Stability.Section06.PeriodSegmentJoin
import Stability.Section06.PeriodSegmentTaperPorts

/-! # Separation after both sets of tapers are attached

The height recovers which arm is in use. The central connection is
outside the closed working strip at every interior parameter value.
The midplanes are excluded only for open passages. -/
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


theorem scale_mem (t : ℝ) : taper c.δ t ∈ Icc (0:ℝ) 1 :=
  ⟨(taper_pos c.small.1 _).le,taper_le_one (by linarith [c.small.2]) _⟩

def track (R η : ℝ) (e : Move b) :=
  Ioo (-(1:ℝ)/12) (1+1/12) ×ˢ closure (port R η e)

def upperStrip (M : ℝ) (x : U) := x 0 ≤ M ∧ x 2 ∈ Ioc (0:ℝ) 1
def lowerStrip (M : ℝ) (x : U) := x 0 ≤ M ∧ x 2 ∈ Ico (-1:ℝ) 0

variable (h : Width b R η) (hl : ∀ i, (l i:ℝ)+1 ≤ M) (hc : c.clear)
  {i j : WireEdge p} {w : Box}
include h hl hc

theorem location (hz : z ∈ track R η ((wireGraph p f).action j)) :
    (z.1 ≤ 0 ↔ upperStrip M (c.joined j z)) ∧
    (1 ≤ z.1 ↔ lowerStrip M (c.joined j z)) ∧
    (c.joined j z 2 = 0 → M < c.joined j z 0) := by
  rcases le_or_gt z.1 0 with u|u
  · rw [c.first j u]
    have hb : c.go j z 0 ≤ M := by rw [go_eq]; exact h.exit_le l f hl hz.2 (c.scale_mem _)
    have hy : c.go j z 2 = 1+z.1*12 := rfl
    unfold upperStrip lowerStrip
    simp only [mem_Ioc,mem_Ico]
    exact ⟨iff_of_true u ⟨hb,by linarith [hz.1.1],by linarith⟩,
      iff_of_false (by linarith) (fun e => by linarith [e.2.2,hz.1.1]),
      fun he => by linarith [hz.1.1]⟩
  rcases le_or_gt 1 z.1 with v|v
  · rw [c.last j v]
    have hb : c.land j z 0 ≤ M := by rw [land_eq]; exact h.entry_le l f hl hz.2 (c.scale_mem _)
    have hy : c.land j z 2 = -1+(z.1-1)*12 := rfl
    unfold upperStrip lowerStrip
    simp only [mem_Ioc,mem_Ico]
    exact ⟨iff_of_false u.not_ge (fun e => by linarith [e.2.1,hz.1.2]),
      iff_of_true v ⟨hb,by linarith,by linarith [hz.1.2]⟩,
      fun he => by linarith [hz.1.2]⟩
  rw [c.middle j ⟨u,v⟩]
  have hx := hc j z ⟨⟨u,v⟩,hz.2⟩
  have hn (he : c.embed j z 0 ≤ M) := not_le_of_gt (hx.resolve_left he.not_gt)
  refine ⟨iff_of_false u.not_ge (fun he => hn he.1 (abs_le.mpr ⟨?_,he.2.2⟩)),
    iff_of_false v.not_ge (fun he => hn he.1 (abs_le.mpr ⟨he.2.1,?_⟩)),?_⟩
  · linarith [he.2.1]
  · linarith [he.2.2]
  intro e
  exact hx.resolve_right (by rw [e,abs_zero]; norm_num)

omit h hl hc in
theorem horizontal_injective {x y : E} {u v : ℝ} (he : horizontal x u = horizontal y v) :
    x = y := by
  funext k
  fin_cases k
  · exact congrFun he 0
  · exact congrFun he 1

theorem unique (hz : z ∈ track R η ((wireGraph p f).action i))
    (hw : w ∈ track R η ((wireGraph p f).action j))
    (he : c.joined i z = c.joined j w) : i = j ∧ z = w := by
  obtain ⟨u,v,_⟩ := c.location h hl hc hz
  rw [he] at u v
  obtain ⟨u',v',_⟩ := c.location h hl hc hw
  have h₀ := u.trans u'.symm
  have h₁ := v.trans v'.symm
  rcases le_or_gt z.1 0 with a|a
  · rw [c.first i a,c.first j (h₀.mp a)] at he
    have hij : i = j := by
      by_contra hn
      rw [go_eq,go_eq] at he
      exact h.exit_ne l f hn hz.2 hw.2 (c.scale_mem _) (c.scale_mem _) (horizontal_injective he)
    subst j
    exact ⟨rfl,arm_injective c.small.1 he⟩
  rcases le_or_gt 1 z.1 with d|d
  · rw [c.last i d,c.last j (h₁.mp d)] at he
    have hij : i = j := by
      by_contra hn
      rw [land_eq,land_eq] at he
      exact h.entry_ne l f hn hz.2 hw.2 (c.scale_mem _) (c.scale_mem _) (horizontal_injective he)
    subst j
    exact ⟨rfl,lowerArm_injective c.small.1 h.large he⟩
  have he' : w.1 ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_not_ge (mt h₀.mpr a.not_ge),lt_of_not_ge (mt h₁.mpr d.not_ge)⟩
  rw [c.middle i ⟨a,d⟩,c.middle j he'] at he
  have hi := c.inner_mem i ⟨a,d⟩ hz.2
  have hj := c.inner_mem j he' hw.2
  have hij : i = j := by
    by_contra hn
    exact disjoint_left.mp (c.separate hn) (mem_image_of_mem _ hi) ⟨w,hj,he.symm⟩
  subst j
  exact ⟨rfl,c.injective i hi hj he⟩

end Connections
end Stability.Period.Routing.Chart.Segment
