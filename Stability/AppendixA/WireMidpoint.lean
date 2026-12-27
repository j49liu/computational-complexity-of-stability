import Stability.AppendixA.WireSuccess

/-! Put a new vertex halfway along the idle success edge. The success
edge now ends at that vertex. An unmarked idle step takes the tape
unchanged to the old entry, even for a block with empty executions. -/
namespace Stability.Wire
open Transfer

variable {I A : Type} {p : Block I A} {i : Bool} {x y : Tape I A} {w : Trace I A}

def splitAtSuccess (p : Block I A) : Block I A := (point I A).seq p none

def fromMidpoint (w : Trace I A) : Trace I A := pause none :: w

@[simp] theorem fromMidpoint_length (w : Trace I A) :
    (fromMidpoint w).length = w.length + 1 := rfl

theorem Located.splitAtSuccess (h : Located p i) : Located (splitAtSuccess p) i :=
  (no_point i).located h

theorem Avoids.splitAtSuccess (h : Avoids p i) : Avoids (splitAtSuccess p) i :=
  (no_point i).seq h (by simp)

theorem Silent.splitAtSuccess (h : Silent p) : Silent (splitAtSuccess p) :=
  Silent.seq (p := point I A) (fun _ _ _ e => False.elim e) h

theorem split_exec : (splitAtSuccess p).Exec x w y ↔
    ∃ a, w = fromMidpoint a ∧ p.Exec x a y := by
  constructor
  · intro h
    unfold splitAtSuccess at h
    obtain ⟨_,a,_,rfl,hf,ha⟩ := h.cut
    obtain ⟨rfl,rfl⟩ := point_exec.mp hf
    exact ⟨a,rfl,ha⟩
  rintro ⟨a,rfl,ha⟩
  have e : (point I A).Exec x [] x := .nil
  exact e.seq ha none

theorem split_epoch : Epoch (splitAtSuccess p) x w y ↔
    ∃ a, w = fromMidpoint a ∧ Epoch p x a y := by
  simp only [epoch_iff,split_exec]

@[simp] theorem split_epoch_fromMidpoint :
    Epoch (splitAtSuccess p) x (fromMidpoint w) y ↔ Epoch p x w y := by
  rw [split_epoch]
  simp [fromMidpoint]

def oldStart (p : Block I A) : (splitAtSuccess p).Q := Sum.inr p.start

theorem midpoint_private (p : Block I A) :
    let g := splitAtSuccess p
    g.start ≠ g.stop ∧ g.start ≠ oldStart p ∧
    (∀ s c b, Edge g s c b g.start ↔ s = g.stop ∧ c = pause none ∧ b = true) ∧
    (∀ c b t, Edge g g.start c b t ↔ c = pause none ∧ b = false ∧ t = oldStart p) := by
  dsimp only
  refine ⟨(by intro e; cases e),(by intro e; cases e),?_,?_⟩
  · intro s c b
    constructor
    · intro e
      cases b
      · exact ((splitAtSuccess p).first (Edge.unmarked.mp e)).elim
      exact ⟨e.endpoints.1,e.endpoints.2.1,rfl⟩
    rintro ⟨rfl,rfl,rfl⟩
    exact .success
  intro c b t
  constructor
  · intro e
    cases b
    · have h := Edge.unmarked.mp e
      unfold splitAtSuccess at h
      cases h with
      | left f => exact False.elim f
      | bridge => exact ⟨rfl,rfl,rfl⟩
    have h := e.endpoints.1
    cases h
  rintro ⟨rfl,rfl,rfl⟩
  exact .act Chain.bridge

end Stability.Wire
