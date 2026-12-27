import Stability.Section06.PeriodSegmentActive

/-! # First exits in the physical vertex regions

Each upper face lies within the straight time interval of the slice.
The active part of that face consists of outgoing apertures. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

namespace Setup
variable {δ : ℚ} (o : Setup p f m δ)

def gate (i : p.Q) : o.data.drawing.Gate i where
  region := o.v.region i
  height := vertical
  vertex := basepoint o.x o.y
  opened := o.v.region_open i
  section_in u hu := ⟨⟨(0,u),⟨by norm_num,hu⟩,rfl⟩,rfl⟩
  ends z hz := by
    have he : z 2 = o.success.center 2 := hz.2.2.2
    rw [success,o.v.marker_center] at he
    exact le_of_eq he
  forward z hz := by
    obtain ⟨w,hw,rfl,_⟩ := o.v.region_closure hz.1
    refine ⟨vertical.differentiableAt,?_⟩
    rw [vertical.hasFDerivAt.fderiv]
    exact Or.inl ⟨_,mem_iUnion.mpr ⟨i,w,hw,rfl⟩,rfl⟩
  constant z hz := by
    obtain ⟨w,hw,rfl,_⟩ := o.v.region_closure hz.1
    exact o.room_constant (mem_iUnion.mpr ⟨i,w,hw,rfl⟩)
  aperture z hz hp := by
    obtain ⟨w,hw,he,ht⟩ := o.v.region_closure (frontier_subset_closure hz.1)
    have ha := o.v.active_room o.isolated o.width o.thin hw (he.symm ▸ hz.2)
    have hl := o.v.region_frontier hz.1 hp he.symm ha.1
    obtain ⟨j,hj,hu⟩ := ha.2 (by linarith)
    have ht' : w.1 ∈ span := ⟨by linarith,by linarith [ht.2]⟩
    exact ⟨j,hj,w.1,ht',w.2,hu,he.symm⟩

def spacing : o.data.drawing.Spacing :=
  o.data.spacing o.gate (o.v.region_disjoint o.width o.thin)

theorem private_sensor (i : p.Q) (hi : i ≠ p.start) : Disjoint (o.v.sensor i) o.success.disk := by
  apply disjoint_left.mpr
  rintro _ ⟨a,ha,rfl⟩ hd
  exact hi (o.v.marker_only p.start o.positive rfl o.thin
    (by linarith [mem_closedBall_zero_iff.mp ha,o.width.positive]) hd)

theorem detect (i : p.Q) : o.v.skeleton ∩ o.v.sensor i ⊆
    (fun a => o.v.atSite i (0,a)) '' square δ := by
  rintro _ ⟨hx,a,ha,rfl⟩
  have hm : (0,a) ∈ room δ :=
    ⟨by norm_num,mem_closedBall_zero_iff.mpr
      (by linarith [mem_closedBall_zero_iff.mp ha,o.width.positive])⟩
  exact ⟨a,(o.v.active_room o.isolated o.width o.thin hm (o.inside hx)).1,rfl⟩

end Setup

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
