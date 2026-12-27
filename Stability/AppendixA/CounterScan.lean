import Stability.AppendixA.CounterMoves

/-! # Nested bound checks and scans

Each long scan saves its destination in a fixed-width word. A nested
simulation on a strictly shorter block must return before the scan advances.
The scan moves a whole stride so that its divisibility test is unchanged.
-/

namespace Stability.Counter
open Exchange Stack
variable {N : ℕ} {S : Type} [Stack S] {P : Program N} {C : ℕ}

def Answers (P : Program N) (S : Type) [Stack S] (m : ℕ) :=
  ∀ l r : S, Reach P (.ask,bar m r,one l) (.done,one l,bar m r)

def Ready (P : Program N) (S : Type) [Stack S] (C : ℕ) :=
  ∀ (t : Tag N) (m : ℕ), m ≤ C → ∀ l r : S,
    Reach P (.scan t,l,bar m r) (t.finish P m,one r,z m l)

theorem finish_step (P : Program N) (t : Tag N) (m : ℕ) (h : t.stride P ≤ m) :
    t.finish P (m-t.stride P) = t.finish P m := by
  cases t <;> try rfl
  next i =>
    have he : (m-den P i) % den P i = m % den P i := by
      have hh := Nat.add_mod_right (m-den P i) (den P i)
      rw [Nat.sub_add_cancel (show den P i ≤ m from h)] at hh
      exact hh.symm
    simp only [Tag.finish,Tag.stride,he]

theorem scan_eval (h : ∀ m < C, Answers P S m) (t : Tag N) (m : ℕ) (hm : m < width N+C)
    (l r : S) : Reach P (.scan t,l,bar m r) (t.finish P m,one r,z m l) := by
  induction m using Nat.strong_induction_on generalizing l with
  | h m ih =>
    by_cases hs : m < width N
    · exact short P t hs l r
    have ht := t.legal P
    have hq := save P t l (bar (m-width N) r)
    rw [bar_nested, Nat.add_sub_of_le (by omega : width N ≤ m)] at hq
    obtain ⟨w,hw⟩ := saved t l
    rw [hw] at hq
    have hb := hq.trans (h _ (by omega : m-width N < C) w r)
    rw [← hw] at hb
    have he := hb.trans (restore P t l (bar (m-width N) r))
    rw [bar_nested, show width N - t.stride P + (m-width N) = m-t.stride P by omega] at he
    have hh := he.trans (ih (m-t.stride P) (by omega) (by omega) _)
    rw [finish_step P t m (by omega),z_add,Nat.sub_add_cancel (by omega : t.stride P ≤ m)] at hh
    exact hh

theorem ready (h : ∀ m < C, Answers P S m) : Ready P S C := by
  intro t m hm
  exact scan_eval h t m (by unfold width;omega)

theorem enter_block (P : Program N) (i : Fin N) (m : ℕ) (hp : 0 < m) (l r : S) :
    Reach P (.exec (some i),one l,bar m r) (.scan (.test i),one l,bar m r) := by
  cases m with
  | zero => omega
  | succ n => simpa only [bar,z_succ] using enter P i l (bar n r)

theorem test_step (h : Ready P S C) (i : Fin N) (c : ℕ) (hp : 0 < c) (hc : c ≤ C) (l r : S) :
    Reach P (.exec (some i),one l,bar c r)
      (if c % den P i = 0 then .inc i else .scan (.back i),one r,bar c l) :=
  (enter_block P i c hp l r).trans (h (.test i) c hc _ _)

theorem group_step (h : Ready P S C) (i : Fin N) (m : ℕ)
    (hm : m + den P i ≤ C) (l r : S) :
    Reach P (.inc i,bar m l,z (den P i) r)
      (.check i,one l,bar (m + (P i).2.val) r) := by
  have h₁ := group P i (bar m l) r
  rw [bar_nested,Nat.add_comm _ m] at h₁
  unfold den at hm
  exact h₁.trans (h (.more i) _ (by omega) _ _)

theorem grow_step (h : Ready P S C) (i : Fin N) (b : Bool) (m : ℕ)
    (hm : m + den P i ≤ C) (l r : S) :
    Reach P (.inc i,bar m (bit b l),z (den P i) r)
      (if b then .scan .exit else .inc i,bar (m+den P i+1) l,r) := by
  have ht := (group_step h i m hm (bit b l) r).trans
    (grow P i b l (bar (m+(P i).2.val) r))
  rw [bar,nil_z,show m+(P i).2.val+1 = m+den P i by unfold den;omega] at ht
  have hu := ht.trans (h (if b then .bad else .ok i) (m+den P i) hm (one l) r)
  cases b
  · have hh := hu.trans (success P i r (bar (m+den P i) l))
    simpa only [bar,nil_z,Bool.false_eq_true,ite_false] using hh
  · have hh := hu.trans (failure P r (bar (m+den P i) l))
    simpa only [bar,nil_z,ite_true] using hh

theorem grow_many (h : Ready P S C) (i : Fin N) (k m : ℕ)
    (hm : m + k * (den P i + 1) ≤ C) (l r : S) :
    Reach P (.inc i,bar m (z k l),z (k*den P i) r)
      (.inc i,bar (m + k * (den P i + 1)) l,r) := by
  induction k generalizing m with
  | zero => simp only [Nat.zero_mul, Nat.add_zero,z_zero]; exact .refl
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    rw [Nat.succ_mul,Nat.succ_mul,z_succ k,Nat.add_comm (k*den P i),← z_add]
    have hs := grow_step h i false m (by omega) (z k l) (z (k*den P i) r)
    have ht := hs.trans (ih (m+den P i+1) (by omega))
    rwa [show m+den P i+1 + k*(den P i+1) = m + (k*(den P i+1)+(den P i+1)) by omega] at ht

end Stability.Counter

