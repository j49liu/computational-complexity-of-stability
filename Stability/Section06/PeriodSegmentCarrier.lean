import Stability.Section06.PeriodSegmentWork

/-! # The compact carrier of a passage and its sensors

A sensor includes the boundary of its inspection square. An open
passage cannot hit that boundary at an interior port point, since the
embedding is locally open there. The remaining pieces at height zero
lie on the smaller closed site disks. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Angle Routing.Cross Filter Topology
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b} (v : WireEmbedding p f R η)

def skeleton :=
  (⋃ i, (fun x => v.atSite i (0,x)) '' closedBall (0:E) (η/2)) ∪
    (⋃ j, v.embed j '' (Icc (0:ℝ) 1 ×ˢ core R η ((wireGraph p f).action j)))

def sensor (i : p.Q) :=
  (fun x => v.atSite i (0,x)) '' closedBall (0:E) (3*η/4)

private theorem face_continuous (i : p.Q) : Continuous (fun x => v.atSite i (0,x)) :=
  (v.atSite_smooth i).continuous.comp (continuous_const.prodMk continuous_id)

theorem compact_sensor (i : p.Q) : IsCompact (v.sensor i) :=
  (isCompact_closedBall _ _).image (v.face_continuous i)

theorem sensor_plane (i : p.Q) {q : U} (hq : q ∈ v.sensor i) : q 2 = 0 := by
  obtain ⟨x,_,rfl⟩ := hq
  rfl

theorem sensor_visit (i : p.Q) :
    MapsTo (fun x => v.atSite i (0,x)) (square η) (v.sensor i) :=
  fun _ hx => mem_image_of_mem _ (ball_subset_closedBall hx)

variable (hw : Width b R η)
include hw

theorem sensor_rooms (i : p.Q) : v.sensor i ⊆ v.rooms := by
  rintro _ ⟨x,hx,rfl⟩
  refine mem_iUnion.mpr ⟨i,(0,x),⟨by norm_num,?_⟩,rfl⟩
  exact closedBall_subset_closedBall (by linarith [hw.positive] : 3*η/4 ≤ 2*η) hx

private theorem compact_passages (a d : ℝ) :
    IsCompact (⋃ j, v.embed j '' (Icc a d ×ˢ core R η ((wireGraph p f).action j))) := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  exact isCompact_iUnion fun j =>
    (isCompact_Icc.prod compact_core).image_of_continuousOn fun z hz =>
      (v.smooth j z (subset_closure (hw.inside _ hz.2))).continuousAt.continuousWithinAt

theorem compact_skeleton : IsCompact v.skeleton :=
  (isCompact_iUnion fun i => (isCompact_closedBall _ _).image (v.face_continuous i)).union
    (v.compact_passages hw 0 1)

theorem sensor_clear (i : p.Q) (j : WireEdge p) {z : Box}
    (hz : z ∈ Ioo (0:ℝ) 1 ×ˢ port R η ((wireGraph p f).action j)) :
    v.embed j z ∉ v.sensor i := by
  rintro ⟨x,hx,he⟩
  have hx' : x ∈ closure (square η) := by
    rwa [square,closure_ball _ (by linarith [hw.positive] : 3*η/4 ≠ 0)]
  obtain ⟨A,hA⟩ := v.regular j z (subset_closure hz.2)
  have hd : HasStrictFDerivAt (v.embed j) (A : Box →L[ℝ] U) z := by
    rw [hA]
    exact (v.smooth j z (subset_closure hz.2)).hasStrictFDerivAt (by simp)
  have ho : v.embed j '' (Ioo (0:ℝ) 1 ×ˢ port R η ((wireGraph p f).action j)) ∈
      𝓝 (v.embed j z) := by
    rw [← hd.map_nhds_eq_of_equiv]
    exact image_mem_map ((isOpen_Ioo.prod open_port).mem_nhds hz)
  rw [← he] at ho
  obtain ⟨x',⟨w,hw',he'⟩,hx'⟩ := mem_closure_iff_nhds.mp hx' _
    ((v.face_continuous i).continuousAt.preimage_mem_nhds ho)
  exact v.clear i j w ⟨hw'.1,subset_closure hw'.2⟩ x' hx' he'.symm

theorem skeleton_work {B : Set U} (hb : v.rooms ⊆ B) : v.skeleton ⊆ v.work B := by
  rintro _ (hu|hu)
  · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hu
    have hx' := closedBall_subset_closedBall (by linarith [hw.positive] : η/2 ≤ 3*η/4) hx
    exact v.work_straight (hb (v.sensor_rooms hw i ⟨x,hx',rfl⟩))
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  exact v.work_passage B j ⟨hz.1,subset_closure (hw.inside _ hz.2)⟩

private theorem plane_outside_middle {u : U} (hu : u ∈ v.skeleton) (h₀ : u 2 = 0)
    (hm : u ∉ ⋃ j, v.embed j '' (Icc (1/56:ℝ) (55/56) ×ˢ core R η ((wireGraph p f).action j))) :
    ∃ (k : p.Q) (a : E), ‖a‖ ≤ η/2 ∧ u = v.atSite k (0,a) := by
  rcases hu with hu|hu
  · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hu
    exact ⟨i,x,mem_closedBall_zero_iff.mp hx,rfl⟩
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  have hp := hw.inside _ hz.2
  rcases le_or_gt z.1 (1/56) with ht|ht
  · have he := v.start j z.1 ht z.2
    rw [Prod.mk.eta] at he
    have hh : 14*z.1 = 0 := (congrFun he 2).symm.trans h₀
    rw [hh] at he
    exact ⟨j.src,z.2,hp.1.le,he⟩
  have ht' : 55/56 ≤ z.1 := le_of_not_gt fun ha =>
    hm (mem_iUnion.mpr ⟨j,z,⟨⟨ht.le,ha.le⟩,hz.2⟩,rfl⟩)
  have he := v.finish j z.1 ht' z.2
  rw [Prod.mk.eta] at he
  have hh : 14*(z.1-1) = 0 := (congrFun he 2).symm.trans h₀
  rw [hh] at he
  exact ⟨j.dst,_,hp.2.le,he⟩

theorem sensor_inside (i : p.Q) :
    ∀ q ∈ v.sensor i, ∀ᶠ u in 𝓝 q, u ∈ v.skeleton → u 2 = 0 → u ∈ v.sensor i := by
  intro q hq
  have hm : q ∉ ⋃ j, v.embed j '' (Icc (1/56:ℝ) (55/56) ×ˢ core R η ((wireGraph p f).action j)) := by
    intro h
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp h
    exact v.sensor_clear hw i j
      ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hw.inside _ hz.2⟩ hq
  have hq' : |q 0 - (v.label i:ℝ)| < 1/2 := by
    obtain ⟨x,hx,rfl⟩ := hq
    change |(v.label i:ℝ) + x 0 - (v.label i:ℝ)| < 1/2
    rw [add_sub_cancel_left]
    have hb : |x 0| ≤ 3*η/4 := (norm_le_pi_norm x 0).trans (mem_closedBall_zero_iff.mp hx)
    linarith [hw.thin]
  have hc : ContinuousAt (fun u : U => |u 0 - (v.label i:ℝ)|) q :=
    ((continuous_apply 0).sub continuous_const).abs.continuousAt
  filter_upwards [(v.compact_passages hw (1/56) (55/56)).isClosed.isOpen_compl.mem_nhds hm,
    hc.eventually (gt_mem_nhds hq')] with u hu hu'
  intro hs h₀
  obtain ⟨k,a,ha,rfl⟩ := v.plane_outside_middle hw hs h₀ hu
  change |(v.label k:ℝ) + a 0 - (v.label i:ℝ)| < 1/2 at hu'
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hu'
  have hb : |a 0| ≤ η/2 := (norm_le_pi_norm a 0).trans ha
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  have hik : v.label i < v.label k + 1 := by
    exact_mod_cast (show (v.label i:ℝ) < v.label k + 1 by linarith [hw.thin])
  have hki : v.label k < v.label i + 1 := by
    exact_mod_cast (show (v.label k:ℝ) < v.label i + 1 by linarith [hw.thin])
  obtain rfl : i = k := v.label.injective (by omega)
  exact ⟨a,mem_closedBall_zero_iff.mpr (by linarith [hw.positive]),rfl⟩

end Stability.Period.Routing.Chart.Segment.WireEmbedding
