import Stability.Section06.PeriodSegmentCounts

/-! Uniform bounds count the gaps between successive hits. For
an empty input set, no accepted segment can contain two hits. -/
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

theorem bounded_iff (o : CounterChart d f N G R η) (e : ℕ) :
    BddAbove {r | o.Count e r} ↔ Set.Finite {k | Rates.Universal.U e k} := by
  constructor
  · rintro ⟨m,hm⟩
    apply (Set.finite_Iic m).subset
    intro k hk
    exact (Nat.le_succ k).trans (hm (o.realizes hk))
  intro he
  obtain ⟨m,hm⟩ := he.bddAbove
  refine ⟨m+1,fun r hr => ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hp
  · exact Nat.zero_le _
  obtain ⟨k,hk,hb⟩ := Count.sound hr hp
  exact hb.trans (Nat.succ_le_succ (hm hk))

theorem Count.empty (hr : o.Count e r) (he : ∀ k, ¬Rates.Universal.U e k) : r = 0 := by
  by_contra! h
  obtain ⟨k,hk,_⟩ := hr.sound (Nat.pos_of_ne_zero h)
  exact he k hk

end CounterChart


end Stability.Period.Routing.Chart.Segment

