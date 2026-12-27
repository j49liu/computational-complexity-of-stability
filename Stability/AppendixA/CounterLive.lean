import Stability.AppendixA.CounterBounded

/-! # Tests on a hypothetical infinite computation

A live configuration of the stream machine admits arbitrarily long
finite runs from that fixed start. Determinism therefore makes every
configuration reached by a finite prefix live as well. -/

namespace Stability.Counter
open Exchange Stack

variable {N : ℕ} {P : Program N}

abbrev Point (N : ℕ) := Pair (State N) Tape

def Live (P : Program N) (x : Point N) := ∀ n, Long (InfStep (table P)) n x

theorem live_exists (h : Immortal (InfStep (table P))) : ∃ x, Live P x := by
  obtain ⟨u,hu⟩ := h
  have hl (n : ℕ) : ∀ i, Long (InfStep (table P)) n (u i) := by
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih => exact fun i => ⟨_,hu i,ih (i+1)⟩
  exact ⟨u 0,fun n => hl n 0⟩

variable {x y : Point N} {l r : Tape} {i : Fin N}

theorem Live.step (h : Live P x) (hm : Move P x y) : Live P y := by
  intro n
  obtain ⟨z,hz,hn⟩ := h (n+1)
  obtain rfl := Exchange.deterministic (reads (table P)) (deterministic P) hm hz
  exact hn

theorem Live.to (h : Live P x) (hr : Reach P x y) : Live P y := by
  induction hr with
  | refl => exact h
  | tail _ hh ih => exact ih.step hh

theorem Live.before (h : Live P x) :
    ∃ j l r, x = Exchange.before (table P j) ap l r := by
  obtain ⟨_,⟨j,l,r,he,_⟩,_⟩ := h 1
  exact ⟨j,l,r,he⟩

theorem Live.exec {q : PC N} (h : Live P (.exec q,l,r)) :
    ∃ i v w, q = some i ∧ l = one v ∧ r = nilbit w := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  exact ⟨_,v,w,he⟩

theorem Live.inc (h : Live P (.inc i,l,r)) :
    (∃ w, r = one w) ∨ ∃ w, r = z (den P i) w := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  · exact .inl ⟨w,he.2.2⟩
  · obtain ⟨rfl,_,hr⟩ := he
    exact .inr ⟨w,hr⟩

theorem Live.check (h : Live P (.check i,l,r)) : ∃ b v, l = one (bit b v) := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  next i b => exact ⟨b,v,he.2.1⟩

theorem Live.good (h : Live P (.good i,l,r)) : ∃ v, l = one v := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  exact ⟨v,he.2.1⟩

theorem Live.fail (h : Live P (.fail,l,r)) : ∃ v, l = one v := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  exact ⟨v,he.1⟩

theorem Live.ask (h : Live P (.ask,l,r)) :
    ∃ w, r = one w := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  all_goals exact ⟨w,he.2⟩

theorem Live.done (h : Live P (.done,l,r)) :
    ∃ t : Tag N, ∃ v, l = ap (memory t) v := by
  obtain ⟨j,v,w,he⟩ := h.before
  cases j <;> simp [Exchange.before,table] at he
  next t => exact ⟨t,v,he.1⟩

theorem Live.not_stop (h : Live P (.exec none,l,r)) : False := by
  obtain ⟨i,_,_,he,_⟩ := h.exec
  contradiction

theorem tape_cases (s : Tape) : ∃ b r, s = bit b r :=
  ⟨s 0,fun n => s (n+1),funext fun n => by cases n <;> rfl⟩

theorem split_tape (n : ℕ) (s : Tape) :
    (∃ m < n, ∃ u, s = bar m u) ∨ ∃ u, s = z n u := by
  induction n generalizing s with
  | zero => exact .inr ⟨_,(z_zero s).symm⟩
  | succ n ih =>
    obtain ⟨b,r,rfl⟩ := tape_cases s
    cases b
    · rcases ih r with ⟨m,hm,u,rfl⟩|⟨u,rfl⟩
      · exact .inl ⟨m+1,by omega,u,(z_succ m (one u)).symm⟩
      · exact .inr ⟨u,(z_succ _ _).symm⟩
    · exact .inl ⟨0,by omega,r,(z_zero _).symm⟩

end Stability.Counter

