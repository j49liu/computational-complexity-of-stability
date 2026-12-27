import Stability.AppendixA.WireFan

/-! Attach a private routine to each exit. -/
namespace Stability.Wire
open Transfer


namespace Fan
variable {I A S T : Type} {x y z : Tape I A} {s t : S} {w a : Trace I A}

variable (p : Fan I A S) (q : S → Fan I A T)
abbrev Joint := p.Q ⊕ (Σ s, (q s).Q)

inductive Step : Graph (Joint p q) I A
  | left {u c v} : p.edge u c v → Step (.inl u) c (.inl v)
  | right (s : S) {u c v} : (q s).edge u c v → Step (.inr ⟨s,u⟩) c (.inr ⟨s,v⟩)
  | bridge (s : S) : Step (.inl (p.stop s)) (pause none) (.inr ⟨s,(q s).start⟩)

theorem splits : Split (Step p q) := by
  intro u c v d r h k
  cases h with
  | left e =>
    cases k with
    | left f =>
      simp only [Sum.inl.injEq]
      exact p.split e f
    | bridge s => exact (p.last s e).elim
  | right s e =>
    cases k with
    | right _ f =>
      rcases (q s).split e f with ⟨rfl,rfl⟩|h
      · exact .inl ⟨rfl,rfl⟩
      exact .inr h
  | bridge s =>
    generalize he : p.stop s = a at k
    cases k with
    | left f => exact (p.last s (he.symm ▸ f)).elim
    | bridge t =>
      obtain rfl := p.stop.injective he
      exact .inl ⟨rfl,rfl⟩

theorem joins : Join (Step p q) := by
  intro u c v d r h k
  cases h with
  | left e =>
    cases k with
    | left f =>
      simp only [Sum.inl.injEq]
      exact p.join e f
  | right s e =>
    cases k with
    | right _ f =>
      rcases (q s).join e f with ⟨rfl,rfl⟩|h
      · exact .inl ⟨rfl,rfl⟩
      exact .inr h
    | bridge _ => exact ((q s).first e).elim
  | bridge s =>
    cases k with
    | right _ e => exact ((q s).first e).elim
    | bridge _ => exact .inl ⟨rfl,rfl⟩

variable [Fintype S]
def thenDo : Fan I A (S × T) where
  Q := Joint p q
  finite := inferInstance
  edge := Step p q
  start := .inl p.start
  stop := ⟨fun a => .inr ⟨a.1,(q a.1).stop a.2⟩,by
    rintro ⟨s,t⟩ ⟨s',t'⟩ he
    simp only [Sum.inr.injEq,Sigma.mk.injEq] at he
    obtain ⟨rfl,h⟩ := he
    exact Prod.ext rfl ((q s).stop.injective (eq_of_heq h))⟩
  first := by intro _ _ h; cases h; exact p.first ‹_›
  last := by
    rintro ⟨s,t⟩ c r h
    cases h with | right _ e => exact ((q s).last t e).elim
  split := splits p q
  join := joins p q
  silent := by
    intro _ _ _ h
    cases h with
    | left e => exact p.silent e
    | right s e => exact (q s).silent e
    | bridge => rfl

end Fan


end Stability.Wire

