import Stability.Section07.ChartPlaced
import Stability.Section06.PeriodSegmentGate
import Stability.Section06.PeriodSegmentPrescription

/-! # From a fixed drawing in three variables to both box layouts

The hypotheses concern one smooth drawing. All site, tube, disk and
inspection positions are specified before approximation. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Routing.Cross (eval)
open FrameData
variable {K η : ℝ} {F : Constants K} {d : FrameData} {m b : ℕ} {H : Type}
  {g : d.Field} {W : d.Windows} {a : Circuit m H} {f : Symbol m H ≃ Stack.Letter b}
  {watch : Set Bool}

abbrev Sketch (W : d.Windows) (F : Constants K) (η : ℝ)
    (a : Circuit m H) (f : Symbol m H ≃ Stack.Letter b) :=
  Drawing d.success d.W W.N d.T d.p d.action (Parameter.base ^ F.m) η (wireGraph a f)

def carrier (D : Sketch W F η a f) :=
  (⋃ i, (D.slice i).face '' Metric.closedBall (0 : Period.Section.E) (η/2)) ∪
    (⋃ j, (D.tube j).embed '' (Icc (0:ℝ) 1 ×ˢ
      core (Parameter.base ^ F.m) η ((wireGraph a f).action j)))

structure PlacementData (d : FrameData) (W : d.Windows) (F : Constants K) (η : ℝ)
    (a : Circuit m H) (f : Symbol m H ≃ Stack.Letter b) (watch : Set Bool) where
  drawing : Sketch W F η a f
  spacing : drawing.Spacing
  inside : carrier drawing ⊆ W.C
  away : Disjoint W.A d.success.disk
  visit : ∀ i ∈ watch, ∀ q, Station a i q →
    MapsTo (drawing.slice q).face (square η) (window W i)
  detect : ∀ i ∈ watch, ∀ q, Station a i q →
    carrier drawing ∩ window W i ⊆ (drawing.slice q).face '' square η
  σ : ℝ
  positive : 0 < σ
  straight : ∀ x ∈ square η, (drawing.slice a.start).face x =
    ![d.success.center 0 + σ*x 0,d.success.center 1 + σ*x 1,d.success.center 2]
  radius : 2*(σ*(3*η/4))^2 < (d.success.h : ℝ)^2
  offsets : ∀ u ∈ W.N ∩ d.success.disk,
    |u 0 - d.success.center 0| < σ*(3*η/4) ∧ |u 1 - d.success.center 1| < σ*(3*η/4)

namespace PlacementData
variable (v : PlacementData d W F η a f watch)

def place (h : Width b (Parameter.base ^ F.m) η)
    (ht : g.Tracks d.p) (hc : v.drawing.Bounds g) : Placed g W F η a f watch where
  net := v.drawing.network h ht hc
  distinct := v.spacing.distinct h ht hc
  separated := v.spacing.separated h ht hc
  clear := v.spacing.clear
  inside := v.inside
  box i := (v.spacing.gate i).exit v.drawing h ht hc
  visit := v.visit
  detect := v.detect
  straight := ⟨v.σ,v.positive,v.straight,v.radius,v.offsets⟩
  away := v.away

end PlacementData

def Embedded (a : Circuit m H) (f : Symbol m H ≃ Stack.Letter b)
    (F : Constants K) (η : ℝ) (watch : Set Bool) :=
  ∃ (d : FrameData) (W : d.Windows) (v : PlacementData d W F η a f watch),
    (∀ x ∈ d.W, ContDiffAt ℝ 2 d.p x) ∧ v.drawing.Prescribed d.X d.Y

open Period.Routing (Close read)

theorem Embedded.uniform (hv : Embedded a f F η watch)
    (h : Width b (Parameter.base ^ F.m) η) :
    ∃ (d : FrameData) (W : d.Windows) (ε : ℝ),
      0 < ε ∧ (∀ x ∈ d.W, ContDiffAt ℝ 2 d.p x) ∧
      ∀ g : d.Field, g.Tracks d.p →
        Close d.W ε d.p g.F → Close d.W ε d.X (read g.X) → Close d.W ε d.Y (read g.Y) →
        Nonempty (Placed g W F η a f watch) := by
  obtain ⟨d,W,v,hp,hv⟩ := hv
  let : Finite (WireEdge a) := WireEdge.finite a f
  have hg : Period.Routing.Chart.Tube.Smooth d.W d.p d.X d.Y :=
    ⟨fun x hx => d.paths.smooth x (d.covered hx),d.smoothX,d.smoothY⟩
  have hm := v.drawing.nominal hv hg (fun x hx => d.paths.curves x (d.covered hx))
    (fun x hx => d.paths.surface x (d.covered hx))
  obtain ⟨ε,he,hc⟩ := v.drawing.uniform h hg hm d.plane
  exact ⟨d,W,ε,he,hp,fun g ht hF hX hY => ⟨v.place h ht (hc g hF hX hY)⟩⟩

end Stability.Radial.Lift.Chart
