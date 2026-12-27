import Stability.Section06.PeriodSegmentWork
import Stability.Section07.ChartFrame

/-! # From local prescriptions to the approximation data -/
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

open Stability.Radial.Lift.Chart (FrameData)

def inspection : Poly := MvPolynomial.X 2

theorem read_inspection (u : U) : read inspection u = u 2 := by
  simp [inspection,read]

theorem inspection_deriv (u : U) : fderiv ℝ (read inspection) u = vertical := by
  rw [show read inspection = (vertical : U → ℝ) from funext read_inspection]
  exact vertical.hasFDerivAt.fderiv

def Reference.frameData {B S : Set U} (h : v.Reference s B r X Y)
    (hx : Branch.Small 1 x) (hy : Branch.Small 4 y)
    (hr : Paths S r) (hc : v.work B ⊆ S) (hd : d.disk ⊆ B) : FrameData where
  action := s.actions
  success := d
  plane := inspection
  z := basepoint x y
  S := S
  W := v.work B
  T := v.directions B
  p := r
  X := X
  Y := Y
  paths := hr
  compact := (v.compact_directions h.compact).image continuous_fst
  covered := hc
  strip u hu he := by
    rw [read_inspection] at he
    exact (h.strip u hu he).mono fun w hw => by rw [hw]; rfl
  smoothX u hu := (h.smooth u hu).fst
  smoothY u hu := (h.smooth u hu).snd
  directions := v.compact_directions h.compact
  work t ht := mem_image_of_mem Prod.fst ht
  frames := h.agreement.frames (fun u hu => (h.flat u hu).2)
  member := hd.trans v.work_straight
  disk u hu := (h.flat u (hd hu)).2.frame
  neg := base_negative s hx hy
  zero := rfl
  base := rfl

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
