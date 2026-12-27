import Stability.Section06.PeriodSegmentStation
import Stability.AppendixA.WindowGraph
import Stability.AppendixA.CountdownMidpoint

/-! # Assigning inspection stations to the two wire circuits -/
namespace Stability.Period.Routing.Chart.Segment
open Set Wire Panel

variable {m : ℕ} {H : Type} {p : Circuit m H} {i : Bool} {q r : p.Q}

structure Stations (p : Circuit m H) (watch : Set Bool) where
  node : Bool → p.Q
  private_node : ∀ i, node i ≠ p.start
  unique : ∀ i ∈ watch, ∀ q, Station p i q → node i = q

theorem Station.unique (hq : Station p i q) (hr : Station p i r) (hi : Located p i) :
    q = r := by
  obtain ⟨s,t,_,he,_⟩ := hi
  let e : WireEdge p := ⟨s,pause (some i),false,t,.act he⟩
  exact ((hq.2 e).mpr rfl).symm.trans ((hr.2 e).mpr rfl)

theorem interpreter_stations (s : WindowCode.System) :
    Nonempty (Stations (WindowCode.graph s) univ) := by
  choose node hn using fun i => station (WindowCode.inspection s i)
  exact ⟨⟨node,fun i => (hn i).1,fun i _ _ hq =>
    (hn i).unique hq (WindowCode.inspection s i)⟩⟩

/-- The countdown circuit watches only the first port. -/
theorem countdown_stations (d : Countdown.Devices) :
    Nonempty (Stations (Countdown.Midpoint.graph d) {false}) := by
  obtain ⟨q,hq⟩ := station (Countdown.Midpoint.inspection d)
  refine ⟨⟨fun _ => q,fun _ => hq.1,?_⟩⟩
  intro i hi r hr
  obtain rfl := mem_singleton_iff.mp hi
  exact hq.unique hr (Countdown.Midpoint.inspection d)

end Stability.Period.Routing.Chart.Segment

