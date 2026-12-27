import Stability.Section06.PeriodSegmentSiteClear
import Stability.Section06.PeriodSegmentMarker
import Stability.Section06.PeriodSegmentRegion

/-! # The open region of the wire graph

Around a site the full square is available over a short interval
of heights. Above it the open region meets the room only through
outgoing ports. The same construction keeps the rim of a rational
success disk out of every passage. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Routing.Cross Filter Topology
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b} (v : WireEmbedding p f R η)

def active :=
  (⋃ i, v.atSite i '' (Ioo (-(1:ℝ)/32) (1/32) ×ˢ square η)) ∪
    ⋃ j, v.embed j '' (Ioo (0:ℝ) 1 ×ˢ port R (2*η/5) ((wireGraph p f).action j))

private theorem site_region (hw : Width b R η) :
    Ioo (-(1:ℝ)/32) (1/32) ×ˢ square η ⊆ room η := by
  intro z hz
  refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,mem_closedBall_zero_iff.mpr ?_⟩
  linarith [mem_ball_zero_iff.mp hz.2,hw.positive]

private theorem port_region (hw : Width b R η) {e : Move b} :
    Ioo (0:ℝ) 1 ×ˢ port R (2*η/5) e ⊆ Icc (0:ℝ) 1 ×ˢ closure (port R η e) := by
  intro z hz
  have hr : 2*η/5/2 < η/2 := by linarith [hw.positive]
  exact ⟨Ioo_subset_Icc_self hz.1,subset_closure ⟨hz.2.1.trans hr,hz.2.2.trans hr⟩⟩

theorem active_work (hw : Width b R η) : v.active ⊆ v.work v.rooms := by
  rintro u (hu|hu)
  · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hu
    exact v.work_straight (mem_iUnion.mpr ⟨i,z,site_region hw hz,rfl⟩)
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  exact v.work_passage _ j (port_region hw hz)

theorem active_bounded (hw : Width b R η) : Bornology.IsBounded v.active :=
  ((v.compact_directions v.compact_rooms).image continuous_fst).isBounded.subset (v.active_work hw)

private theorem passage_open (hw : Width b R η) (j : WireEdge p) :
    IsOpen (v.embed j '' (Ioo (0:ℝ) 1 ×ˢ port R (2*η/5) ((wireGraph p f).action j))) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have hc := (port_region hw hz).2
  obtain ⟨L,hL⟩ := v.regular j z hc
  have hd : HasStrictFDerivAt (v.embed j) (L : Box →L[ℝ] U) z := by
    rw [hL]
    exact (v.smooth j z hc).hasStrictFDerivAt (by simp)
  rw [← hd.map_nhds_eq_of_equiv]
  exact image_mem_map ((isOpen_Ioo.prod open_port).mem_nhds hz)

variable (hi : v.Isolated) (hw : Width b R η) (ht : η < 1/4)
  (i : p.Q) {δ : ℚ} (hδ : 0 < δ) (h : η = (δ:ℝ))

include hi hw ht h in
theorem marker_passage (j : WireEdge p) (z : Box)
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j))) :
    (v.marker i δ hδ).Q (v.embed j z) ≠ 0 := by
  intro hq
  obtain ⟨hr,he⟩ := ((v.marker i δ hδ).vanishes _).mp hq
  have hm := v.marker_disk i hδ h (show v.embed j z ∈ (v.marker i δ hδ).disk from ⟨hr.le,he⟩)
  obtain ⟨k,w,hw',he'⟩ := mem_iUnion.mp hm
  rw [v.marker_center] at he
  change v.embed j z 2 = 0 at he
  rcases hi k w hw' j z hz he' with ⟨_,ht'⟩|⟨_,ht'⟩
  · have hf := v.start j z.1 (by linarith) z.2
    rw [Prod.mk.eta] at hf
    rw [hf] at hq he
    change 14*z.1 = 0 at he
    rw [he] at hq
    exact v.marker_ne_zero i hδ h ht j.src
      (mem_ball_zero_iff.mpr (by linarith [closed_port_bound hz.2,hw.positive]) :
        z.2 ∈ square η) hq
  have hf := v.finish j z.1 (by linarith) z.2
  rw [Prod.mk.eta] at hf
  rw [hf] at hq he
  change 14*(z.1-1) = 0 at he
  rw [he] at hq
  exact v.marker_ne_zero i hδ h ht j.dst (x:=act R ((wireGraph p f).action j) z.2)
    (mem_ball_zero_iff.mpr (by linarith [closed_port_bound (hw.arrival_mem hz.2),hw.positive])) hq

include hi hw ht h in
theorem active_marker {u : U} (hu : u ∈ v.active) : (v.marker i δ hδ).Q u ≠ 0 := by
  rcases hu with hu|hu
  · obtain ⟨k,⟨t,x⟩,hz,rfl⟩ := mem_iUnion.mp hu
    intro hq
    have he := (((v.marker i δ hδ).vanishes _).mp hq).2
    rw [v.marker_center] at he
    change t = 0 at he
    subst t
    exact v.marker_ne_zero i hδ h ht k hz.2 hq
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  exact v.marker_passage hi hw ht i hδ h j z (port_region hw hz)

theorem active_open (hw : Width b R η) : IsOpen v.active :=
  (isOpen_iUnion fun i => v.atSite_open i _ (isOpen_Ioo.prod isOpen_ball)).union
    (isOpen_iUnion (v.passage_open hw))

include hi hw ht in
/-- Above the central open square every active point of a room
is already inside the small outgoing port. -/
theorem active_room {i : p.Q} {z : Box} (hz : z ∈ room η) (ha : v.atSite i z ∈ v.active) :
    z.2 ∈ square η ∧ (1/32 ≤ z.1 →
      ∃ j : WireEdge p, j.src = i ∧ z.2 ∈ port R (2*η/5) ((wireGraph p f).action j)) := by
  rcases ha with ha|ha
  · obtain ⟨k,w,hw',he⟩ := mem_iUnion.mp ha
    have hki := v.site_unique hw ht (site_region hw hw') hz he
    subst k
    obtain rfl := v.atSite_inj i he
    exact ⟨hw'.2,fun hh => (hw'.1.2.not_ge hh).elim⟩
  obtain ⟨j,w,hw',he⟩ := mem_iUnion.mp ha
  have hm := port_region hw hw'
  rcases hi i z hz j w hm he.symm with ⟨rfl,hs⟩|⟨rfl,hs⟩
  · have he' : v.atSite j.src z = v.atSite j.src (14*w.1,w.2) :=
      he.symm.trans (v.start j w.1 (by linarith) w.2)
    rw [v.atSite_inj j.src he']
    exact ⟨section_mem hw.positive (hw'.2.1.trans (by linarith [hw.positive])),fun _ => ⟨j,rfl,hw'.2⟩⟩
  have he' : v.atSite j.dst z = v.atSite j.dst
      (14*(w.1-1),act R ((wireGraph p f).action j) w.2) :=
    he.symm.trans (v.finish j w.1 (by linarith) w.2)
  rw [v.atSite_inj j.dst he']
  refine ⟨section_mem hw.positive (hw'.2.2.trans (by linarith [hw.positive])),?_⟩
  intro hh
  change 1/32 ≤ 14*(w.1-1) at hh
  linarith [hw'.1.2]

include hi hw ht h in
theorem active_disk {u : U} (hu : u ∈ v.active ∩ (v.marker i δ hδ).disk) :
    ∃ x ∈ square η, u = v.atSite i (0,x) := by
  obtain ⟨k,⟨t,x⟩,hz,rfl⟩ := mem_iUnion.mp (v.marker_disk i hδ h hu.2)
  have he := hu.2.2
  rw [v.marker_center] at he
  change t = 0 at he
  subst t
  have hk := v.marker_only i hδ h ht (mem_closedBall_zero_iff.mp hz.2) hu.2
  subst k
  exact ⟨x,(v.active_room hi hw ht hz hu.1).1,rfl⟩

end Stability.Period.Routing.Chart.Segment.WireEmbedding
