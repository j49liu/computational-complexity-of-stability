import Stability.AppendixA.CounterSimulation

/-! # A bound on the reachable configurations forces halting

One finite initial tape with enough reserve realizes every step through
the proposed bound. A nonhalting run has strictly increasing rank, hence
all these simulated configurations must be distinct.
-/
namespace Stability.Counter
open Exchange

class Separated (S : Type) [Stack S] where
  inj : ∀ {b c : Bool} {x y : S}, bit b x = bit c y → b = c ∧ x = y

instance : Separated Bits where
  inj := fun h => List.cons.inj h

instance : Separated Tape where
  inj h := ⟨congrFun h 0,funext fun n => congrFun h (n+1)⟩

variable {S : Type} [Stack S] [Separated S]

theorem prefix_le {m n : ℕ} {x y : S} (h : z m x = bar n y) : m ≤ n := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [z_succ] at h
    cases n with
    | zero =>
      rw [bar,z_zero] at h
      exact Bool.false_ne_true (Separated.inj h).1 |>.elim
    | succ n =>
      rw [bar,z_succ] at h
      exact Nat.succ_le_succ (ih (Separated.inj h).2)

theorem bar_index {m n : ℕ} {x y : S} (h : bar m x = bar n y) : m = n :=
  le_antisymm (prefix_le h) (prefix_le h.symm)

variable {N : ℕ}

def place (C : ℕ) (x : Reg N) : Pair (State N) Bits :=
  (.exec x.1,one [],bar x.2 (z (C-x.2) []))

theorem place_inj (C : ℕ) : Function.Injective (place (N := N) C) := by
  intro x y h
  exact Prod.ext (State.exec.inj (congrArg Prod.fst h))
    (bar_index (congrArg (fun p => p.2.2) h))

theorem place_reach (P : Program N) (n k : ℕ) (h : n ≤ k) :
    Relation.ReflTransGen (FinStep (table P))
      (place (run P k).2 (run P 0)) (place (run P k).2 (run P n)) := by
  have hm : (run P n).2 ≤ (run P k).2 := monotone P h
  have hp := positive P n
  have hh := run_reach (ready_at P Bits k) n hm [] (z ((run P k).2-(run P n).2) [])
  rw [z_add,show (run P n).2-1+((run P k).2-(run P n).2) = (run P k).2-1 by omega] at hh
  exact hh

theorem bounded_halts (P : Program N) (h : Bounded (FinStep (table P))) : Halts P := by
  by_contra hn
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl,hr⟩ := hk (place (run P k).2 (run P 0))
  let f : Fin (k+1) → ↥l.toFinset :=
    fun i => ⟨place (run P k).2 (run P i.val),List.mem_toFinset.mpr
      (hr _ (place_reach P _ k (Nat.le_of_lt_succ i.isLt)))⟩
  have hi : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply (ranks P hn).injective
    exact congrArg rank (place_inj (run P k).2 (congrArg Subtype.val hij))
  have hh := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,Fintype.card_coe] at hh
  exact (Nat.not_succ_le_self k) (hh.trans (l.toFinset_card_le.trans hl))

end Stability.Counter

