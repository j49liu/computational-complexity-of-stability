import Stability.AppendixA.WirePath

/-! Reversible finite blocks with distinct alternatives on both sides.
Reversing a block undoes its action on the whole tape. -/
namespace Stability.Wire
open Transfer


structure Block (I A : Type) where
  Q : Type
  finite : Fintype Q
  edge : Graph Q I A
  start : Q
  stop : Q
  first : ∀ ⦃q c⦄, ¬edge q c start
  last : ∀ ⦃c q⦄, ¬edge stop c q
  split : Split edge
  join : Join edge

variable {I A : Type} {p : Block I A} {x y z : Tape I A} {w v : Trace I A}

attribute [instance] Block.finite

def Block.Exec (p : Block I A) (x : Tape I A) (w : Trace I A) (y : Tape I A) :=
  Path p.edge p.start x w p.stop y

theorem Block.Exec.unique (h : p.Exec x w y) (k : p.Exec x v z) : w = v ∧ y = z :=
  Path.unique h k p.split p.last

def Block.back (p : Block I A) : Block I A where
  Q := p.Q
  finite := p.finite
  edge := inv p.edge
  start := p.stop
  stop := p.start
  first := fun _ _ h => p.last h
  last := fun _ _ h => p.first h
  split := by
    intro q c r d s h k
    rcases p.join h k with ⟨he,hr⟩|a
    · exact .inl ⟨by simpa using congrArg rev he,hr⟩
    · exact .inr (by simpa [rev] using a)
  join := by
    intro q c r d s h k
    rcases p.split h k with ⟨he,hr⟩|a
    · exact .inl ⟨by simpa using congrArg rev he,hr⟩
    exact .inr a

theorem Block.Exec.back (h : p.Exec x w y) : p.back.Exec y (undo w) x := Path.back h

theorem Block.Exec.original (h : p.back.Exec y w x) : p.Exec x (undo w) y := by
  have h' : Path (inv p.edge) p.stop y w p.start x := h
  simpa only [inv_inv,Block.Exec] using h'.back

theorem Block.Exec.restored (h : p.Exec x w y) (k : p.back.Exec y v z) :
    v = undo w ∧ z = x := k.unique h.back

def point (I A : Type) : Block I A where
  Q := Unit
  finite := inferInstance
  edge := fun _ _ _ => False
  start := ()
  stop := ()
  first := by simp
  last := by simp
  split := by simp [Split]
  join := by simp [Join]

theorem point_exec : (point I A).Exec x w y ↔ w = [] ∧ y = x := by
  have h : (point I A).Exec x [] x := .nil
  constructor
  · exact fun a => a.unique h
  rintro ⟨rfl,rfl⟩
  exact h


end Stability.Wire
