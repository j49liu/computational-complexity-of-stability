import Stability.Section06.PeriodSegmentRealization
import Stability.Section06.PeriodSegmentRegular
import Stability.Section06.PeriodSegmentAccess
import Stability.Section06.PeriodSegmentMarker
import Stability.Section06.PeriodRationalPaths

/-! # Data preceding the choice of the success and inspection disks

The remaining analytic condition concerns the reference path on
a neighborhood of the compact graph. -/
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

structure Setup (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (m : ℕ) (δ : ℚ) where
  width : Width b (rho^m) δ
  thin : (δ:ℝ) < 1/4
  v : WireEmbedding p f (rho^m) δ
  isolated : v.Isolated
  x : ℝ
  y : ℝ
  hx : Branch.Small 1 x
  hy : Branch.Small 4 y
  s : Pull.System x y
  r : U → Z
  X : U → ℝ
  Y : U → ℝ
  installed : v.Installed s r X Y

/-- The six parity and transversality tests for the reference path,
together with its second derivative on the compact working region. -/
def Setup.Ready {δ : ℚ} (o : Setup p f m δ) : Prop :=
  (∃ S, o.v.work o.v.rooms ⊆ S ∧ Paths S o.r) ∧
  ∀ u ∈ o.v.work o.v.rooms, ContDiffAt ℝ 2 o.r u

namespace Setup
variable {δ : ℚ} (o : Setup p f m δ)

include o in
theorem positive : 0 < δ := by exact_mod_cast o.width.positive

def success := o.v.marker p.start δ o.positive

theorem disk : o.success.disk ⊆ o.v.rooms := o.v.marker_disk p.start o.positive rfl

theorem room_constant : o.v.rooms ⊆ Constant o.r (basepoint o.x o.y) (o.v.work o.v.rooms) :=
  fun u hu => ⟨o.v.work_straight hu,(o.installed.reference.flat u hu).1⟩

theorem curve : ∀ u ∈ o.v.work o.v.rooms, OnCurves (o.r u) ∧ o.r u ∈ Surface :=
  fun u hu => ⟨o.installed.reference.curves u hu,o.installed.reference.surface u hu⟩

theorem smooth : ∀ u ∈ o.v.work o.v.rooms, ContDiffAt ℝ 1 o.r u :=
  o.installed.reference.smooth_ref

theorem frames : ∀ t ∈ o.v.directions o.v.rooms,
    Frame o.s.actions o.r o.X o.Y t.1 t.2 :=
  o.installed.tubes.frames (fun u hu => (o.installed.reference.flat u hu).2)

theorem exists_setup (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (hw : Width b (rho^m) δ) (ht : (δ:ℝ) < 1/4)
    (hx : Branch.Small 1 x) (hy : Branch.Small 4 y) (s : Pull.System x y) :
    Nonempty (Setup p f m δ) := by
  obtain ⟨v,hi,r,X,Y,h⟩ := install p f hw ht s
  exact ⟨⟨hw,ht,v,hi,x,y,hx,hy,s,r,X,Y,h⟩⟩

end Setup

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
