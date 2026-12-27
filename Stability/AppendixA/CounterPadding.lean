import Stability.AppendixA.CounterNumbered

/-! # Recovering the compiler output from a padded time

For a printer with running time c, the transcript contains one cutoff
simulation on each index through T. Recovery uses only this transcript.
The budget below counts simulated printer steps. It does not charge
for the implementation of the simulator or for processing the transcript.
-/

namespace Stability.Counter.Print.Padding
open PortWalk PortWalk.Tape Rates.Universal

abbrev Table := List Transition
abbrev Printer := ℕ → ℕ → Table
abbrev Cost := ℕ → ℕ → ℕ
abbrev Transcript := List (Option (ℕ × Table))

def clock (c : Cost) (j n : ℕ) := j+n+11 + ∑ i ∈ Finset.range (n+1), c j i

theorem clock_strict (c : Cost) (j : ℕ) : StrictMono (clock c j) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold clock
  rw [Finset.sum_range_succ (c j) (n+1)]
  omega

theorem clock_large (c : Cost) (j n : ℕ) : j+n+10 < clock c j n := by
  unfold clock
  omega

theorem cost_le (c : Cost) (j n i : ℕ) (hi : i ≤ n) : c j i ≤ clock c j n := by
  have h : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  exact (Finset.single_le_sum (f := c j) (fun _ _ => Nat.zero_le _) h).trans
    (Nat.le_add_left _ _)

def probe (p : Printer) (c : Cost) (j T i : ℕ) : Option (ℕ × Table) :=
  if c j i ≤ T then some (c j i,p j i) else none

def probes (p : Printer) (c : Cost) (j T : ℕ) : Transcript :=
  (List.range (T+1)).map (probe p c j T)

def charged (c : Cost) (j T : ℕ) :=
  ∑ i ∈ Finset.range (T+1), min (c j i) T

theorem charged_le (c : Cost) (j T : ℕ) : charged c j T ≤ (T+1)*T := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (T+1), T :=
      Finset.sum_le_sum (fun _ _ => min_le_right _ _)
    _ = _ := by simp

def answer (l : Transcript) (i : ℕ) : Option (ℕ × Table) := l.getD i none

def observed (T : ℕ) (l : Transcript) (i : ℕ) :=
  ((answer l i).getD (T+1,[])).1

def select (j T : ℕ) (l : Transcript) :=
  (List.range (T+1)).find? (fun n => decide (clock (fun _ => observed T l) j n = T))

def recover (j T : ℕ) (l : Transcript) : Option (ℕ × Table) :=
  (select j T l).bind (fun n => (answer l n).map (fun v => (n,v.2)))

variable {p : Printer} {c : Cost} {j T i n : ℕ}

theorem answer_probe (hi : i ≤ T) :
    answer (probes p c j T) i = probe p c j T i := by
  rw [answer,List.getD_eq_getElem?_getD,probes,List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

theorem observed_eq (p : Printer) (c : Cost) (j T : ℕ) (hi : i ≤ T) :
    observed T (probes p c j T) i = if c j i ≤ T then c j i else T+1 := by
  rw [observed,answer_probe hi,probe]
  split <;> rfl

theorem exact_clock (p : Printer) (c : Cost) (j n T : ℕ) (hn : n ≤ T) :
    clock (fun _ => observed T (probes p c j T)) j n = T ↔ clock c j n = T := by
  let d : Cost := fun _ => observed T (probes p c j T)
  have hsame (he : ∀ i, i ≤ n → c j i ≤ T) : clock d j n = clock c j n := by
    unfold clock
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (observed_eq p c j T (hi'.trans hn)).trans (ite_eq_left (he i hi'))
  change clock d j n = T ↔ _
  constructor
  · intro h
    have he : ∀ i, i ≤ n → c j i ≤ T := by
      intro i hi
      have hm := (cost_le d j n i hi).trans h.le
      change observed T (probes p c j T) i ≤ T at hm
      rw [observed_eq _ _ _ _ (hi.trans hn)] at hm
      split at hm <;> omega
    exact (hsame he).symm.trans h
  intro h
  exact (hsame fun i hi => (cost_le c j n i hi).trans h.le).trans h

theorem select_iff (p : Printer) (c : Cost) (j n T : ℕ) :
    select j T (probes p c j T) = some n ↔ clock c j n = T := by
  have hs : ∀ k, select j T (probes p c j T) = some k → clock c j k = T := by
    intro k h
    have hk : k ≤ T := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some h))
    have ht := List.find?_some h
    exact (exact_clock p c j k T hk).mp (of_decide_eq_true ht)
  refine ⟨hs n,fun h => ?_⟩
  have hn : n ≤ T := by have := clock_large c j n; omega
  cases he : select j T (probes p c j T) with
  | some m =>
    have hm := (clock_strict c j).injective ((hs m he).trans h.symm)
    rw [hm]
  | none =>
    have hp := List.find?_eq_none.mp he n (List.mem_range.mpr (by omega))
    exact (hp (decide_eq_true ((exact_clock _ _ _ _ _ hn).mpr h))).elim

theorem recover_iff (p : Printer) (c : Cost) (j n T : ℕ) (r : Table) :
    recover j T (probes p c j T) = some (n,r) ↔ clock c j n = T ∧ r = p j n := by
  have he (m : ℕ) (h : clock c j m = T) :
      answer (probes p c j T) m = some (c j m,p j m) := by
    have hm := clock_large c j m
    rw [answer_probe (by omega),probe,ite_eq_left ((cost_le c j m m le_rfl).trans h.le)]
  unfold recover
  constructor
  · intro e
    cases hs : select j T (probes p c j T) with
    | none => simp [hs] at e
    | some m =>
      have hm := (select_iff p c j m T).mp hs
      rw [hs] at e
      change (answer (probes p c j T) m).map (fun v => (m,v.2)) = some (n,r) at e
      rw [he m hm] at e
      have eq := Option.some.inj e
      change (m,p j m) = (n,r) at eq
      cases eq
      exact ⟨hm,rfl⟩
  rintro ⟨h,rfl⟩
  rw [(select_iff p c j n T).mpr h]
  change (answer (probes p c j T) n).map (fun v => (n,v.2)) = some (n,p j n)
  rw [he n h]
  rfl

theorem recovered_bounds (hp : ∀ j i, (p j i).length ≤ c j i) {r : Table}
    (he : recover j T (probes p c j T) = some (n,r)) :
    j+n+10 < T ∧ r.length ≤ T := by
  obtain ⟨h,rfl⟩ := (recover_iff _ _ _ _ _ _).mp he
  exact ⟨(clock_large c j n).trans_eq h,(hp _ _).trans ((cost_le c j n n le_rfl).trans h.le)⟩

theorem recovered_compiler :
    ∃ p : Printer, Primrec₂ p ∧ ∀ c : Cost, (∀ j i, (p j i).length ≤ c j i) →
    ∀ j n T r, recover j T (probes p c j T) = some (n,r) →
      j+n+10 < T ∧ r.length ≤ T ∧ charged c j T ≤ (T+1)*T ∧
      ∃ N : ℕ, 0 < N ∧ ∃ M : Machine (Fin N), r = matrix M ∧
        ((∃ x, Infinite M.run x) ↔ ¬U j n) ∧
        ((∃ x, TwoSided M.ports.step x) ↔ ¬U j n) := by
  obtain ⟨p,hp,h⟩ := numbered_compiler
  refine ⟨p,hp,?_⟩
  intro c hc j n T r he
  have bounds := recovered_bounds hc he
  obtain ⟨_,rfl⟩ := (recover_iff _ _ _ _ _ _).mp he
  exact ⟨bounds.1,bounds.2,charged_le _ _ _,h j n⟩

end Stability.Counter.Print.Padding
