import Stability.Section07.ChartPhysical
import Stability.Section06.PeriodSegmentSight
import Stability.Section06.PeriodSegmentInterior

/-! Local data for the unweighted chart. The geometric requirements
refer to individual sections, interiors and port choices. None asks
for a symbolic execution or a bound on its duration. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Section (E)


def panel (P : Chart) (i : Bool) := if i then P.B else P.A

variable {K : ℝ} {F : Constants K} {P : Chart} {s : WindowCode.System}
  {b : ℕ} {η : ℝ} {f : Symbol s.m s.H ≃ Stack.Letter b} {seen : U → ℕ → Prop}

structure Sections (P : Chart) (F : Constants K) (seen : U → ℕ → Prop)
    (s : WindowCode.System) (f : Symbol s.m s.H ≃ Stack.Letter b) (η : ℝ) where
  net : Period.Routing.Chart.Segment.Network P.N P.G (Parameter.base ^ F.m) η (wireGraph (graph s) f)
  distinct : net.Distinct
  separated : ∀ j, (net.tube j).Separated
  clear : ∀ q, net.Clear q
  inside : net.interior ⊆ P.C
  ports : ∀ γ a d, P.Epoch γ a d → net.Ports γ a d
  entry : ∀ u ∈ P.N, P.hit u → ∃ x ∈ square η, u = (net.site (graph s).start).embed x
  hits : ∀ x ∈ square η, P.hit ((net.site (graph s).start).embed x)
  visit : ∀ i q, Station (graph s) i q → ∀ x ∈ square η, (net.site q).embed x ∈ panel P i
  detect : ∀ i q, Station (graph s) i q → ∀ u ∈ net.interior, u ∈ panel P i →
    ∃ x ∈ square η, u = (net.site q).embed x
  measure : ∀ i q, Station (graph s) i q → ∀ x ∈ square η, ∀ j,
    Period.Routing.Chart.Segment.Signal (Parameter.base ^ F.m) η ((net.site q).real x) j → seen ((net.site q).embed x) j

namespace Sections
variable (o : Sections P F seen s f η)

def point (u : U) : Period.Section.E :=
  Classical.epsilon fun x => x ∈ square η ∧ u = (o.net.site (graph s).start).embed x

def decode (u : U) := Transfer.decodeTape f ((o.net.site (graph s).start).read b (o.point u))

theorem decoder {u : U} {x : Period.Section.E} (hx : x ∈ square η)
    (he : u = (o.net.site (graph s).start).embed x) :
    o.decode u = Transfer.decodeTape f ((o.net.site (graph s).start).read b x) := by
  have hg : o.point u ∈ square η ∧ u = (o.net.site (graph s).start).embed (o.point u) :=
    Classical.epsilon_spec (p := fun z => z ∈ square η ∧ u = (o.net.site (graph s).start).embed z)
      ⟨x,hx,he⟩
  rw [decode,(o.distinct _ _ _ hg.1 _ hx (hg.2.symm.trans he)).2]

end Sections


end Stability.Radial.Lift.Chart
