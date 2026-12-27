import Stability.AppendixA.TransferUnique

/-! A transfer graph records each crossing and each idle entrance
to one of the two inspection vertices. A trace includes no tape data
other than the letters actually read or written by its edges. -/
namespace Stability.Wire
open Transfer


abbrev Label (I A : Type) := Move I A × Option Bool
abbrev Trace (I A : Type) := List (Label I A)
abbrev Graph (Q I A : Type) := Q → Label I A → Q → Prop

variable {Q I A : Type}

def step (c : Move I A) : Label I A := (c,none)
def pause (b : Option Bool) : Label I A := (.idle,b)
def rev (c : Label I A) : Label I A := (reverse c.1,c.2)
def inv (g : Graph Q I A) : Graph Q I A := fun q c r => g r (rev c) q
def undo (w : Trace I A) := w.reverse.map rev

@[simp] theorem rev_rev (c : Label I A) : rev (rev c) = c := by simp [rev]
@[simp] theorem inv_inv (g : Graph Q I A) : inv (inv g) = g := by
  funext p a q
  simp [inv]
@[simp] theorem undo_undo (w : Trace I A) : undo (undo w) = w := by
  simp [undo,List.map_reverse,Function.comp_def]

def Split (g : Graph Q I A) :=
  ∀ ⦃p c q d r⦄, g p c q → g p d r → (c = d ∧ q = r) ∨ Separate c.1 d.1
def Join (g : Graph Q I A) :=
  ∀ ⦃p c q d r⦄, g q c p → g r d p → (c = d ∧ q = r) ∨ Separate (reverse c.1) (reverse d.1)

inductive Path (g : Graph Q I A) : Q → Tape I A → Trace I A → Q → Tape I A → Prop
  | nil {p x} : Path g p x [] p x
  | cons {p x c q y w r z} : g p c q → Acts c.1 x y → Path g q y w r z → Path g p x (c::w) r z

variable {g : Graph Q I A} {p q r : Q} {x y z : Tape I A} {w v : Trace I A}

theorem Path.append (h : Path g p x w q y) (k : Path g q y v r z) :
    Path g p x (w ++ v) r z := by
  induction h with
  | nil => exact k
  | cons e a _ ih => exact .cons e a (ih k)

theorem Path.back (h : Path g p x w q y) : Path (inv g) q y (undo w) p x := by
  induction h with
  | nil => exact .nil
  | @cons p x c q y w r z e a _ ih =>
    simp only [undo,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]
    exact ih.append (.cons (by simpa only [inv,rev_rev]) a.backward .nil)

theorem Path.unique (h : Path g p x w q y) (k : Path g p x v q z)
    (hs : Split g) (ht : ∀ ⦃c r⦄, ¬ g q c r) : w = v ∧ y = z := by
  induction h generalizing v with
  | nil =>
    cases k with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ _ => exact (ht e).elim
  | cons e a _ ih =>
    cases k with
    | nil => exact (ht e).elim
    | cons f b k =>
      rcases hs e f with ⟨rfl,rfl⟩ | h'
      · obtain rfl := a.det b
        obtain ⟨rfl,rfl⟩ := ih k ht
        exact ⟨rfl,rfl⟩
      exact (h'.excludes a b).elim


end Stability.Wire

