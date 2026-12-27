import Stability.AppendixA.WireLink

/-! Executions of the joined routines agree on the whole intermediate tape. -/
namespace Stability.Wire
open Transfer


namespace Fan
variable {I A S T : Type} {x y z : Tape I A} {s t : S} {w a : Trace I A}

variable {p q : Fan I A S}

theorem Exec.connect (h : p.Exec x w s y) (k : q.Exec z a s y) :
    (p.connect q).Exec x (w ++ pause none :: undo a) z :=
  (Path.lift (f := Link p q) Sum.inl (fun _ _ _ e => .left e) h).append
    (.cons (.bridge s) .idle (Path.lift (f := Link p q) Sum.inr
      (fun _ _ _ f => .right f) (Path.back k)))

theorem backward {u v : q.Q} (h : Path (Link p q) (.inr u) x w (.inr v) y) :
    Path (inv q.edge) u x w v y := by
  induction w generalizing u x with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
    cases h with
    | cons e a k => cases e with | right e => exact .cons e a (ih k)

theorem separate {u : p.Q} (h : Path (Link p q) (.inl u) x w (.inr q.start) y) :
    ∃ a b z s, w = a ++ pause none :: undo b ∧
      Path p.edge u x a (p.stop s) z ∧ q.Exec y b s z := by
  induction w generalizing x u with
  | nil => cases h
  | cons c w ih =>
    cases h with
    | cons e a k =>
      cases e with
      | left e =>
        obtain ⟨b,d,z,s,rfl,hb,hd⟩ := ih k
        exact ⟨_,_,_,_,rfl,.cons e a hb,hd⟩
      | bridge t =>
        cases a
        have hg := (backward k).back
        rw [inv_inv] at hg
        exact ⟨[],undo w,_,t,by simp,.nil,hg⟩

theorem connected (h : (p.connect q).Exec x w y) :
    ∃ a b z s, w = a ++ pause none :: undo b ∧ p.Exec x a s z ∧ q.Exec y b s z :=
  separate (p := p) (q := q) (u := p.start) h

end Fan


end Stability.Wire

