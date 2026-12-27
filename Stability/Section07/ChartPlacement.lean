import Stability.Section07.ChartWindows
import Stability.Section07.ChartDrawing

/-! # The circuit layout for both reductions

The same graph supplies the sections, the first exits and the
inspection windows. The success disk uses unit spatial scale. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding.Setup
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Radial.Lift.Chart (FrameData)
open Panel Filter Topology
variable {n b m : ℕ} {H : Type} {p : Circuit n H} {f : Symbol n H ≃ Letter b}
    {δ : ℚ} {watch : Set Bool} (o : Setup p f m δ) (h : o.Ready) (a : Stations p watch)

open Stability.Radial.Lift.Chart (window PlacementData Embedded)

theorem window_eq (i : Bool) : window (o.windows h a) i = o.v.sensor (a.node i) := by
  cases i <;> rfl

theorem origin (u : E) : o.v.atSite p.start (0,u) =
    ![o.success.center 0 + 1*u 0,o.success.center 1 + 1*u 1,o.success.center 2] := by
  rw [success,o.v.marker_center]
  simp [atSite,horizontal,siteCenter]

theorem offsets (u : U) (hu : u ∈ o.v.active ∩ o.success.disk) :
    |u 0 - o.success.center 0| < 1*(3*(δ:ℝ)/4) ∧
      |u 1 - o.success.center 1| < 1*(3*(δ:ℝ)/4) := by
  obtain ⟨x,hx,rfl⟩ := o.v.active_disk o.isolated o.width o.thin p.start o.positive rfl hu
  have hb (j : Fin 2) : |x j| < 3*(δ:ℝ)/4 :=
    (norm_le_pi_norm x j).trans_lt (mem_ball_zero_iff.mp hx)
  rw [o.origin]
  simpa using And.intro (hb 0) (hb 1)

variable {K : ℝ} (F : Radial.Constants K)
  (c : Setup p f F.m δ) (hc : c.Ready)

def placement : PlacementData (c.frame hc) (c.windows hc a) F δ p f watch where
  drawing := c.data.drawing
  spacing := c.spacing
  inside := Subset.rfl
  away := c.private_sensor _ (a.private_node false)
  visit i hi q hq := by
    rw [c.window_eq hc a i,a.unique i hi q hq]
    exact c.v.sensor_visit q
  detect i hi q hq := by
    rw [c.window_eq hc a i,a.unique i hi q hq]
    exact c.detect q
  σ := 1
  positive := zero_lt_one
  straight x _ := c.origin x
  radius := by
    rw [one_mul]
    exact c.v.marker_radius p.start c.positive rfl
  offsets := c.offsets

include c hc a in
theorem embedded : Embedded p f F δ watch :=
  ⟨c.frame hc,c.windows hc a,placement a F c hc,hc.2,c.prescribed⟩

end Stability.Period.Routing.Chart.Segment.WireEmbedding.Setup
