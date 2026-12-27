import Stability.AppendixA.WireBranchPath

/-! Join two routines at matching exits and run the second in reverse. -/
namespace Stability.Wire
open Transfer


namespace Fan
variable {I A S T : Type} {x y z : Tape I A} {s t : S} {w a : Trace I A}

variable (p q : Fan I A S)

inductive Link : Graph (p.Q ⊕ q.Q) I A
  | left {u c v} : p.edge u c v → Link (.inl u) c (.inl v)
  | right {u c v} : inv q.edge u c v → Link (.inr u) c (.inr v)
  | bridge (s : S) : Link (.inl (p.stop s)) (pause none) (.inr (q.stop s))

def connect : Block I A where
  Q := p.Q ⊕ q.Q
  finite := inferInstance
  edge := Link p q
  start := .inl p.start
  stop := .inr q.start
  first := by intro _ _ h; cases h; exact p.first ‹_›
  last := by intro _ _ h; cases h with | right e => exact q.first e
  split := by
    intro u c v d r h k
    cases h with
    | left e =>
      cases k with
      | left f => simp only [Sum.inl.injEq]; exact p.split e f
      | bridge s => exact (p.last s e).elim
    | right e =>
      cases k with
      | right f =>
        rcases q.join e f with ⟨he,rfl⟩|h
        · exact .inl ⟨by simpa using congrArg rev he,rfl⟩
        exact .inr (by simpa [rev] using h)
    | bridge s =>
      generalize he : p.stop s = a at k
      cases k with
      | left f => exact (p.last s (he.symm ▸ f)).elim
      | bridge t =>
        obtain rfl := p.stop.injective he
        exact .inl ⟨rfl,rfl⟩
  join := by
    intro u c v d r h k
    cases h with
    | left e =>
      cases k with
      | left f => simp only [Sum.inl.injEq]; exact p.join e f
    | right e =>
      cases k with
      | right f =>
        rcases q.split e f with ⟨he,rfl⟩|h
        · exact .inl ⟨by simpa using congrArg rev he,rfl⟩
        exact .inr h
      | bridge s => exact (q.last s e).elim
    | bridge s =>
      generalize he : q.stop s = a at k
      cases k with
      | right f => rw [← he] at f; exact (q.last s f).elim
      | bridge t =>
        obtain rfl := q.stop.injective he
        exact .inl ⟨rfl,rfl⟩

theorem silent_connect : Silent (p.connect q) := by
  intro u c v h
  cases h with
  | left e => exact p.silent e
  | right e => exact @q.silent _ (rev c) _ e
  | bridge => rfl

end Fan


end Stability.Wire

