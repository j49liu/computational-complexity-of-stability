import Stability.Section06.PeriodChartNetwork
import Stability.Section07.ChartReplay

/-! # Smooth input for constructing the rational field and its readout

The inspection plane is specified before approximation. The progress
covectors include its differential on the two sections. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

open Stability.Period (Actions Law)
open Stability.Period.Routing (Paths Close)
open Stability.Period.Routing.Cross (Form)
open Stability.Period.Routing.Chart (Z Frame Negative Constant Realized calibrate_sections)

structure FrameData where
  action : Actions
  success : Success
  plane : Poly
  z : Z
  S : Set U
  W : Set U
  T : Set (U × Period.Routing.Cross.Form)
  p : U → Z
  X : U → ℝ
  Y : U → ℝ
  paths : Paths S p
  compact : IsCompact W
  covered : W ⊆ S
  strip : ∀ x ∈ W, read plane x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0
  smoothX : ∀ x ∈ W, ContDiffAt ℝ 1 X x
  smoothY : ∀ x ∈ W, ContDiffAt ℝ 1 Y x
  directions : IsCompact T
  work : ∀ t ∈ T, t.1 ∈ W
  frames : ∀ t ∈ T, Period.Routing.Chart.Frame action p X Y t.1 t.2
  member : success.disk ⊆ W
  disk : ∀ x ∈ success.disk, Period.Routing.Chart.Frame action p X Y x Period.Routing.Chart.vertical
  neg : Negative z
  zero : z .angle = 0
  base : z .base = 1

namespace FrameData
variable (b : FrameData)

abbrev Field := Realized b.success b.W b.T b.plane

structure Windows where
  N : Set U
  C : Set U
  A : Set U
  B : Set U
  active : IsOpen N
  bounded : Bornology.IsBounded N
  compact : IsCompact C
  contained : C ⊆ N
  avoids : ∀ x ∈ N, b.success.Q x ≠ 0
  closed : IsClosed A
  finiteB : IsCompact B
  privateB : Disjoint B b.success.disk
  vertices : A ∪ B ⊆ Constant b.p b.z b.W
  plane : ∀ x ∈ A ∪ B, read b.plane x = 0
  passes : ∀ x ∈ C, x ∈ A ∪ B → (x,fderiv ℝ (read b.plane) x) ∈ b.T
  insideA : ∀ x ∈ C, x ∈ A → ∀ᶠ u in 𝓝 x, u ∈ C → read b.plane u = 0 → u ∈ A
  insideB : ∀ x ∈ C, x ∈ B → ∀ᶠ u in 𝓝 x, u ∈ C → read b.plane u = 0 → u ∈ B

variable {b} (W : b.Windows) (f : b.Field)

theorem Windows.up (x : U) (hx : x ∈ W.C) (ha : x ∈ W.A ∪ W.B) :
    0 < slope (eval f.G) (read b.plane) x :=
  (f.active _ (W.passes x hx ha) (W.avoids x (W.contained hx))).1

def Windows.chart (q : ℚ) : Chart where
  H := f.H
  success := b.success
  D := f.gauge q
  Y := b.plane
  N := W.N
  C := W.C
  A := W.A
  B := W.B
  active := W.active
  bounded := W.bounded
  compact := W.compact
  contained := W.contained
  avoids := W.avoids
  closed := W.closed
  finiteB := W.finiteB
  privateB := W.privateB
  oriented := f.up
  atA := ⟨fun x hx => W.plane x (.inl hx),fun x hx ha => W.up f x hx (.inl ha),W.insideA⟩
  atB := ⟨fun x hx => W.plane x (.inr hx),fun x hx ha => W.up f x hx (.inr ha),W.insideB⟩

end FrameData
end Chart
end Stability.Radial.Lift
