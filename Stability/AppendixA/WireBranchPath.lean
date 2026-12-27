import Stability.AppendixA.WireBranch

/-! Decomposition at the unique connector. -/
namespace Stability.Wire
open Transfer


namespace Fan
variable {I A S T : Type} {x y z : Tape I A} {s t : S} {w a : Trace I A}

variable {p : Fan I A S} {q : S → Fan I A T} {i : T}

theorem after {u : (q s).Q} {v : (q t).Q}
    (h : Path (Step p q) (.inr ⟨s,u⟩) x w (.inr ⟨t,v⟩) y) :
    ∃ e : s = t, Path (q t).edge (e ▸ u) x w v y := by
  induction w generalizing u x with
  | nil =>
    generalize he : (Sigma.mk t v : Σ i, (q i).Q) = f at h
    cases h
    cases he
    exact ⟨rfl,.nil⟩
  | cons c w ih =>
    cases h with
    | cons e a k =>
      cases e with
      | right _ e =>
        obtain ⟨rfl,hg⟩ := ih k
        exact ⟨rfl,.cons e a hg⟩

theorem detach {u : p.Q} {v : (q s).Q}
    (h : Path (Step p q) (.inl u) x w (.inr ⟨s,v⟩) y) :
    ∃ a b z, w = a ++ pause none :: b ∧ Path p.edge u x a (p.stop s) z ∧
      Path (q s).edge (q s).start z b v y := by
  induction w generalizing x u with
  | nil => cases h
  | cons c w ih =>
    cases h with
    | cons e a k =>
      cases e with
      | left e =>
        obtain ⟨b,d,z,rfl,hb,hd⟩ := ih k
        exact ⟨_,_,_,rfl,.cons e a hb,hd⟩
      | bridge t =>
        cases a
        obtain ⟨rfl,hg⟩ := after k
        exact ⟨[],_,_,rfl,.nil,hg⟩

variable [Fintype S]

theorem Exec.next (h : p.Exec x w s y) (k : (q s).Exec y a i z) :
    (p.thenDo q).Exec x (w ++ pause none :: a) (s,i) z := by
  have e := Path.lift (f := Step p q) Sum.inl (fun _ _ _ e => .left e) h
  exact e.append (.cons (.bridge s) .idle
    (Path.lift (f := Step p q) (fun v => Sum.inr ⟨s,v⟩) (fun _ _ _ f => .right _ f) k))

theorem Exec.cut (h : (p.thenDo q).Exec x w (s,i) y) :
    ∃ a b z, w = a ++ pause none :: b ∧ p.Exec x a s z ∧ (q s).Exec z b i y :=
  detach (p := p) (q := q) (s := s) (v := (q s).stop i) h

end Fan


end Stability.Wire
