import Stability.Section06.PeriodSegmentGates
import Stability.Section06.PeriodSegmentStations
import Stability.Section07.ChartReference

/-! # Inspection windows on the compact embedded circuit -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding.Setup
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Radial.Lift.Chart (FrameData)
open Panel Filter Topology
variable {n b m : ℕ} {H : Type} {p : Circuit n H} {f : Symbol n H ≃ Letter b}
    {δ : ℚ} {watch : Set Bool} (o : Setup p f m δ) (h : o.Ready) (a : Stations p watch)

def frame : FrameData :=
  o.installed.reference.frameData o.hx o.hy h.1.choose_spec.2 h.1.choose_spec.1 o.disk

theorem sensors : o.v.sensor (a.node false) ∪ o.v.sensor (a.node true) ⊆ o.v.rooms :=
  union_subset (o.v.sensor_rooms o.width _) (o.v.sensor_rooms o.width _)

def windows : (o.frame h).Windows where
  N := o.v.active
  C := o.v.skeleton
  A := o.v.sensor (a.node false)
  B := o.v.sensor (a.node true)
  active := o.v.active_open o.width
  bounded := o.v.active_bounded o.width
  compact := o.v.compact_skeleton o.width
  contained := o.inside
  avoids _ hu := o.v.active_marker o.isolated o.width o.thin p.start o.positive rfl hu
  closed := (o.v.compact_sensor _).isClosed
  finiteB := o.v.compact_sensor _
  privateB := o.private_sensor _ (a.private_node true)
  vertices := (o.sensors a).trans o.room_constant
  plane u hu := by
    change read inspection u = 0
    rw [read_inspection]
    exact hu.elim (o.v.sensor_plane _) (o.v.sensor_plane _)
  passes u _ hu := by
    change (u,fderiv ℝ (read inspection) u) ∈ o.v.directions o.v.rooms
    rw [inspection_deriv]
    exact Or.inl ⟨u,o.sensors a hu,rfl⟩
  insideA u _ hu := (o.v.sensor_inside o.width _ u hu).mono fun _ hw hv he =>
    hw hv ((read_inspection _).symm.trans he)
  insideB u _ hu := (o.v.sensor_inside o.width _ u hu).mono fun _ hw hv he =>
    hw hv ((read_inspection _).symm.trans he)

end Stability.Period.Routing.Chart.Segment.WireEmbedding.Setup
