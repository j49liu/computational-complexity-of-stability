import Stability.Section07.ChartBoxes
import Stability.Section07.ChartStraight
import Stability.Section07.HomAssembly
import Stability.Section07.ChartAssembly

/-! # From one family of boxes to each local layout

The two layouts use different inspection sites. Both use the same
straight middle section and the same first-exit argument. All choices
of the rational parameter in the readout use these same boxes. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Routing.Cross (eval)
open FrameData
variable {K η : ℝ} {F : Constants K} {d : FrameData} {m b : ℕ} {H : Type}
  {g : d.Field} {W : d.Windows} {a : Circuit m H} {f : Symbol m H ≃ Stack.Letter b}
  {s : WindowCode.System} {c : Countdown.Devices}

structure Placed (g : d.Field) (W : d.Windows) (F : Constants K) (η : ℝ)
    (a : Circuit m H) (f : Symbol m H ≃ Stack.Letter b) (watch : Set Bool)
    extends Boxes g W F η a f watch where
  straight : Straight (W.chart g 0) (net.site a.start)
  away : Disjoint W.A d.success.disk

def Placed.sections {f : Symbol s.m s.H ≃ Stack.Letter b}
    (v : Placed g W F η (graph s) f univ) (ht : g.Tracks d.p)
    (h : Width b (Parameter.base ^ F.m) η) (q : ℚ) :
    Sections (W.chart g q) F (sample g W F η) s f η where
  net := v.net
  distinct := v.distinct
  separated := v.separated
  clear := v.clear
  inside := v.inside
  ports := fun _ _ _ he => v.toBoxes.ports ht h he.lt.le
    (fun t ht => (he.path t ht).symm) he.last
  entry := v.straight.entry
  hits := v.straight.hits
  visit := fun i q hq _ hx => v.visit i (mem_univ _) q hq hx
  detect := fun i _ hq _ hu hw => v.toBoxes.at_site (mem_univ i) hq hu hw
  measure := fun i _ hq _ hx _ hs => v.toBoxes.measure (mem_univ i) hq hx hs

def Placed.layout {f : Symbol c.m c.H ≃ Stack.Letter b}
    (v : Placed g W F η (Countdown.Midpoint.graph c) f {false}) (ht : g.Tracks d.p)
    (h : Width b (Parameter.base ^ F.m) η) (q : ℚ) :
    Homogeneous.Layout (W.chart g q) F (sample g W F η) c f η where
  net := v.net
  distinct := v.distinct
  separated := v.separated
  clear := v.clear
  inside := v.inside
  ports := fun _ _ _ hac _ he hγ => v.toBoxes.ports ht h hac hγ he
  visit := v.visit false rfl
  detect := fun _ hq _ hu hw => v.toBoxes.at_site rfl hq hu hw
  measure := fun _ hq _ hx _ hs => v.toBoxes.measure rfl hq hx hs
  σ := v.straight.σ
  positive := v.straight.positive
  wide := v.straight.wide
  away := v.away
  straight := v.straight.straight

open Period.Routing (Close read)

end Stability.Radial.Lift.Chart
