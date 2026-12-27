import Stability.AppendixA.WireBlock

/-! Sequential composition uses one idle connector. Its optional
mark records the entrance to an inspection vertex. -/
namespace Stability.Wire
open Transfer


variable {I A : Type} (p q : Block I A) (b : Option Bool)

inductive Chain : Graph (p.Q ⊕ q.Q) I A
  | left {s c t} : p.edge s c t → Chain (.inl s) c (.inl t)
  | right {s c t} : q.edge s c t → Chain (.inr s) c (.inr t)
  | bridge : Chain (.inl p.stop) (pause b) (.inr q.start)

theorem Chain.split : Split (Chain p q b) := by
  intro s c t d r h k
  cases h <;> cases k
  · simp only [Sum.inl.injEq]
    apply p.split <;> assumption
  · exact (p.last ‹_›).elim
  · simp only [Sum.inr.injEq]
    apply q.split <;> assumption
  · exact (p.last ‹_›).elim
  · exact .inl ⟨rfl,rfl⟩

theorem Chain.join : Join (Chain p q b) := by
  intro s c t d r h k
  cases h <;> cases k
  · simp only [Sum.inl.injEq]
    apply p.join <;> assumption
  · simp only [Sum.inr.injEq]
    apply q.join <;> assumption
  · exact (q.first ‹_›).elim
  · exact (q.first ‹_›).elim
  · exact .inl ⟨rfl,rfl⟩

def Block.seq : Block I A where
  Q := p.Q ⊕ q.Q
  finite := inferInstance
  edge := Chain p q b
  start := .inl p.start
  stop := .inr q.stop
  first := by intro t c h; cases h; exact p.first ‹_›
  last := by intro c t h; cases h; exact q.last ‹_›
  split := Chain.split _ _ _
  join := Chain.join _ _ _

variable {p q b} {x y z : Tape I A} {w v a : Trace I A}

theorem Path.lift {Q R : Type} {g : Graph Q I A} {f : Graph R I A} (e : Q → R)
    (he : ∀ ⦃p c r⦄, g p c r → f (e p) c (e r)) {s t : Q} (h : Path g s x w t y) :
    Path f (e s) x w (e t) y := by
  induction h with
  | nil => exact .nil
  | cons k u _ ih => exact .cons (he k) u ih

theorem Block.Exec.seq (h : p.Exec x w y) (k : q.Exec y v z) (b : Option Bool) :
    (p.seq q b).Exec x (w ++ pause b :: v) z := by
  have h' : Path (Chain p q b) (.inl p.start) x w (.inl p.stop) y :=
    Path.lift (f := Chain p q b) Sum.inl (fun _ _ _ e => .left e) h
  exact h'.append (.cons .bridge .idle (Path.lift (f := Chain p q b) Sum.inr (fun _ _ _ e => .right e) k))

theorem Chain.only_right {u t : q.Q}
    (h : Path (Chain p q b) (.inr u) x w (.inr t) y) : Path q.edge u x w t y := by
  induction w generalizing u x with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons e a k => cases e with | right e => exact .cons e a (ih k)

theorem Chain.cut {s : p.Q} {t : q.Q} (h : Path (Chain p q b) (.inl s) x a (.inr t) z) :
    ∃ w v y, a = w ++ pause b :: v ∧ Path p.edge s x w p.stop y ∧ Path q.edge q.start y v t z := by
  induction a generalizing s x with
  | nil => cases h
  | cons c a ih =>
    cases h with
    | cons e k h =>
      cases e with
      | left e =>
        obtain ⟨w,v,y,rfl,h₁,h₂⟩ := ih h
        exact ⟨c::w,v,y,rfl,.cons e k h₁,h₂⟩
      | bridge =>
        cases k
        exact ⟨[],a,_,rfl,.nil,only_right h⟩

theorem Block.Exec.cut (h : (p.seq q b).Exec x a z) :
    ∃ w v y, a = w ++ pause b :: v ∧ p.Exec x w y ∧ q.Exec y v z :=
  Chain.cut (p := p) (q := q) (b := b) h


end Stability.Wire
