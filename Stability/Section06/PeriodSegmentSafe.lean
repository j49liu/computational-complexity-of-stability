import Stability.Section06.PeriodSegmentGenerators
import Stability.Section06.PeriodSegmentCut

/-! # A system of generators with even cut counts

The negative-branch circle avoids all three cuts, including at the
common basepoint. Each oval traverses the same curve twice. Reversing
any of these paths preserves the corresponding cut condition. -/
namespace Stability.Period.Routing.Chart.Tube.Motion
open Pull

theorem safe_generators {x y : ℝ} (hx : Branch.Small 1 x) (hy : Branch.Small 4 y)
    (hp : 0 < x) (hq : 0 < y) :
    ∃ s : Pull.System x y, (∀ F, Cuts F → F (basepoint x y) ≠ 0) ∧
      ∀ i, SafeLoop (loop s i) := by
  obtain ⟨s,a,b,hc,hb,hl,hl',hr,hr'⟩ := generators hx hy
  have avoid (F : Z → ℝ) (hf : Cuts F) (t : ℝ) :
      F (chart (Pull.Circle.path x y) t) ≠ 0 := by
    rcases hf with rfl|rfl|rfl
    · exact hp.ne'
    · exact hq.ne'
    · exact circle_avoids hx hy hp hq t
  have base : SafeLoop (chart (Pull.Circle.path x y)) :=
    ⟨circle_smooth hx hy,fun _ => .inl hp.ne',
      fun F hf t ht => (avoid F hf t ht).elim,.inr avoid⟩
  have rev {q : Param ℝ} (h : SafeLoop (chart q)) : SafeLoop (chart q.reverse) := by
    have he : chart q.reverse = fun t => chart q (1-t) := by
      funext t i
      cases i <;> rfl
    rw [he]
    exact h.reverse
  refine ⟨s,?_,?_⟩
  · intro F hf
    rw [← at_ref (Pull.Circle.based hx hy).start]
    exact avoid F hf 0
  intro i
  unfold loop
  cases i
  · rw [hc]
    exact base
  · rw [hb]
    exact rev base
  · rw [hl]
    exact (oval_left_good a hy hq).safe
  · rw [hl',hl]
    exact rev (oval_left_good a hy hq).safe
  · rw [hr]
    exact (oval_right_good b hx hp).safe
  · rw [hr',hr]
    exact rev (oval_right_good b hx hp).safe

end Stability.Period.Routing.Chart.Tube.Motion
