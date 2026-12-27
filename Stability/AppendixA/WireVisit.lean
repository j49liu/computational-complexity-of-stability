import Stability.AppendixA.WirePlain

/-! A private inspection vertex between a block and its inverse. -/
namespace Stability.Wire
open Transfer


variable {I A : Type} {p q : Block I A} {x y : Tape I A} {w : Trace I A} {i j : Bool}

def visit (p : Block I A) (b : Bool) := (p.seq (point I A) (some b)).seq p.back none
def report (b : Bool) (w : Trace I A) := w ++ pause (some b) :: pause none :: undo w

theorem report_length (b : Bool) (w : Trace I A) : (report b w).length = 2*w.length+2 := by
  simp [report,undo]; omega

theorem Block.Exec.visit (h : p.Exec x w y) (b : Bool) :
    (Wire.visit p b).Exec x (report b w) x := by
  have e : (point I A).Exec y [] y := .nil
  simpa [report,Wire.visit] using (h.seq e (some b)).seq h.back none

theorem visit_iff : (visit p i).Exec x w y ↔ y = x ∧ ∃ a z, p.Exec x a z ∧ w = report i a := by
  constructor
  · intro h
    unfold visit at h
    obtain ⟨_,_,_,_,ha,_⟩ := h.cut
    obtain ⟨a,_,z,_,h',_⟩ := ha.cut
    have e := h.unique (h'.visit i)
    exact ⟨e.2,a,z,h',e.1⟩
  rintro ⟨rfl,a,z,h,rfl⟩
  exact h.visit i

def Avoids (p : Block I A) (b : Bool) := ∀ ⦃s c t⦄, p.edge s c t → c.2 ≠ some b

/-- Exactly one marked idle edge, followed by one idle edge. -/
def Located (p : Block I A) (b : Bool) :=
  ∃ s t r, p.edge s (pause (some b)) t ∧ p.edge t (pause none) r ∧
    ∀ ⦃u c v⦄, p.edge u c v → c.2 = some b → u = s ∧ c = pause (some b) ∧ v = t

theorem Silent.avoids (h : Silent p) (b : Bool) : Avoids p b :=
  fun _ _ _ e => by rw [h e]; simp

theorem Avoids.seq (h : Avoids p i) (g : Avoids q i) {b : Option Bool} (hb : b ≠ some i) :
    Avoids (p.seq q b) i := by
  intro s c t e
  cases e with
  | left e => exact h e
  | right e => exact g e
  | bridge => exact hb

theorem no_point (i : Bool) : Avoids (point I A) i := fun _ _ _ h => False.elim h

theorem Silent.other (h : Silent p) (hne : i ≠ j) : Avoids (visit p i) j :=
  ((h.avoids _).seq (no_point _) (by simp [hne])).seq (h.back.avoids _) (by simp)

theorem Silent.located (h : Silent p) (i : Bool) : Located (visit p i) i := by
  refine ⟨Sum.inl (Sum.inl p.stop),Sum.inl (Sum.inr ()),Sum.inr p.back.start,
    Chain.left Chain.bridge,Chain.bridge,?_⟩
  intro u c v e he
  cases e with
  | left g =>
    cases g with
    | left g => exact (h.avoids i g he).elim
    | right g => exact False.elim g
    | bridge => exact ⟨rfl,rfl,rfl⟩
  | right g => exact (h.back.avoids i g he).elim
  | bridge => cases he


end Stability.Wire

