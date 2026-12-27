import Stability.Section06.PeriodSegmentIndividual

/-! Finiteness on each trajectory requires no test or restriction
on the index set. It suffices to remain in the chart between hits. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


namespace CounterChart
variable {d : Devices} {b : ℕ} {f : Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {e r : ℕ}

theorem finite_hits_on (o : CounterChart d f N G R η) (γ : ℝ → U)
    (T : Set ℝ) (hit : ∀ a ∈ T, o.hit (γ a))
    (hg : ∀ a ∈ T, ∀ c ∈ T, a ≤ c →
      ∀ t ∈ Icc a c, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N) :
    Set.Finite T := by
  let start := (graph d).start
  let x (t : ℝ) := Classical.epsilon fun z => z ∈ square η ∧ γ t = (o.net.site start).embed z
  have hx (t : ℝ) (ht : t ∈ T) :
      x t ∈ square η ∧ γ t = (o.net.site start).embed (x t) :=
    Classical.epsilon_spec (p := fun z => z ∈ square η ∧ γ t = (o.net.site start).embed z)
      (o.entry _ (hg t ht t ht le_rfl t ⟨le_rfl,le_rfl⟩).2 (hit t ht))
  apply finite_of_drop (d := d) (fun t => Transfer.decodeTape f ((o.net.site start).read b (x t)))
  intro a ha c hc hlt
  have hp := hg a ha c hc hlt.le
  obtain ⟨l,hl,hr⟩ := Network.decode o.width o.distinct o.separated o.smooth
    (fun t h => (hp t h).1) (o.ports γ a c hlt.le (hit a ha) (hit c hc) hp) (o.clear start)
    hlt.le (hx a ha).1 (hx c hc).1 (hx a ha).2 (hx c hc).2
  refine ⟨logs l,of_path hr,?_⟩
  have hcnt : 0 < (logs l).length := by
    rw [logs_length]
    exact hl.success_pos o.width hlt
  exact List.ne_nil_of_length_pos hcnt

theorem finite_hits (o : CounterChart d f N G R η) (γ : ℝ → U)
    (hg : ∀ a, o.hit (γ a) → ∀ c, o.hit (γ c) → a ≤ c →
      ∀ t ∈ Icc a c, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N) :
    Set.Finite {a | o.hit (γ a)} :=
  o.finite_hits_on γ _ (fun _ h => h) hg

end CounterChart


end Stability.Period.Routing.Chart.Segment
