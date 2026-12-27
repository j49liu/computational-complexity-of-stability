import Stability.AppendixA.CounterScan

/-! # Simulation of the program inside a block of zeros

The marker following the counter separates occupied cells from the
reserve. The last attempted increase consumes that marker's successor
when the reserve is exhausted, and returns the whole block to its caller.
-/

namespace Stability.Counter
open Exchange Stack
variable {N : ℕ} {S : Type} [Stack S] {P : Program N} {C : ℕ}

theorem tick_reach (h : Ready P S C) (x : Reg N) (hp : 0 < x.2)
    (hc : (tick P x).2 ≤ C) (l r : S) :
    Reach P (.exec x.1,one l,bar x.2 (z ((tick P x).2-x.2) r))
      (.exec (tick P x).1,one l,bar (tick P x).2 r) := by
  rcases x with ⟨_|i,c⟩
  · simp only [tick,Nat.sub_self,z_zero]; exact .refl
  simp only [tick] at hc ⊢
  change 0 < c at hp
  by_cases hd : c % den P i = 0
  · rw [ite_eq_left hd] at hc ⊢
    simp only [Nat.add_sub_cancel_left]
    have ht := test_step h i c hp ((Nat.le_add_right c _).trans hc) l (z (c / den P i) r)
    rw [ite_eq_left hd] at ht
    have he : c / den P i * (den P i+1) = c + c / den P i := by
      rw [Nat.mul_add,div_eq hd,Nat.mul_one]
    have hg := grow_many h i (c / den P i) 0 (by rw [he,zero_add];exact hc) r (one l)
    rw [bar,z_zero,div_eq hd,zero_add,he] at hg
    exact (ht.trans hg).trans (jump P i _ l)
  · rw [ite_eq_right hd] at hc ⊢
    simp only [Nat.sub_self,z_zero]
    have ht := test_step h i c hp hc l r
    rw [ite_eq_right hd] at ht
    exact ht.trans (h (.back i) c hc _ _)

theorem run_reach (h : Ready P S C) (n : ℕ) (hc : (run P n).2 ≤ C) (l r : S) :
    Reach P (.exec (pc N 0),one l,bar 1 (z ((run P n).2-1) r))
      (.exec (run P n).1,one l,bar (run P n).2 r) := by
  induction n generalizing r with
  | zero => simp only [run,Nat.sub_self,z_zero];exact .refl
  | succ n ih =>
    rw [run] at hc ⊢
    have hm := tick_ge P (run P n)
    have hs := positive P n
    have hh := ih (hm.trans hc) (z ((tick P (run P n)).2-(run P n).2) r)
    rw [z_add,show (run P n).2 - 1 + ((tick P (run P n)).2-(run P n).2) =
      (tick P (run P n)).2 - 1 by omega] at hh
    exact hh.trans (tick_reach h _ hs hc l r)

theorem exhaust (h : Ready P S C) (x : Reg N) (hp : 0 < x.2)
    (p : ℕ) (hc : x.2+p+1 = C) (hd : C ≤ (tick P x).2) (l r : S) :
    Reach P (.exec x.1,one l,bar x.2 (bar p r)) (.done,one l,bar C r) := by
  rcases x with ⟨_|i,c⟩
  · simp only [tick] at hd
    simp only at hc
    omega
  change 0 < c at hp
  change c+p+1 = C at hc
  simp only [tick] at hd
  split at hd
  next hm =>
    have hd' : p+1 ≤ c / den P i := by omega
    have ht := test_step h i c hp (by omega) l (bar p r)
    rw [ite_eq_left hm] at ht
    let d := den P i
    let u := c - (p+1)*d
    have he : (p+1)*d + u = c := by
      have hb := Nat.mul_le_mul_right d hd'
      rw [show c/den P i*d = c from div_eq hm] at hb
      exact Nat.add_sub_of_le hb
    rw [Nat.succ_mul] at he
    have hg := grow_many h i p 0 (by unfold d at he;rw [Nat.mul_add];omega)
      (one r) (z d (bar u l))
    have hs : p * den P i + (d+u) = c := by rw [← Nat.add_assoc];exact he
    rw [bar,z_zero,zero_add,z_add d,z_add,hs] at hg
    rw [← z_add d u] at hg
    have hx := grow_step h i true (p*(d+1)) (by
      change p*(d+1)+d ≤ C
      rw [Nat.mul_add]
      omega) r (bar u l)
    have hy := ((ht.trans hg).trans hx).trans
      (h .exit u (by omega) (bar (p*(d+1)+d+1) r) l)
    rw [bar_nested,show u+(p*(d+1)+d+1) = C by rw [Nat.mul_add]; omega] at hy
    exact hy
  next => omega

theorem crossing (P : Program N) (C : ℕ) (hp : 2 ≤ C) (h : ∃ n, C ≤ (run P n).2) :
    ∃ n, (run P n).2 < C ∧ C ≤ (tick P (run P n)).2 := by
  obtain ⟨n,hn⟩ := h
  induction n with
  | zero => simp [run] at hn; omega
  | succ n ih =>
    rcases lt_or_ge (run P n).2 C with he|he
    · exact ⟨n,he,hn⟩
    · exact ih he

theorem answer (P : Program N) (S : Type) [Stack S] (m : ℕ)
    (h : ∃ n, m ≤ (run P n).2) : Answers P S m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hh : Ready P S m := ready fun i hi => ih i hi <| by
      obtain ⟨n,hn⟩ := h
      exact ⟨n,hi.le.trans hn⟩
    intro l r
    rcases m with _|_|m
    · simpa only [bar,z_zero] using query_zero P l r
    · simpa only [bar,z_succ,z_zero] using query_one P l r
    obtain ⟨n,hc,hd⟩ := crossing P (m+2) (by omega) h
    let p := m+1 - (run P n).2
    have hp := positive P n
    have he : (run P n).2+p+1 = m+2 := by unfold p;omega
    have hs := run_reach hh n hc.le l (bar p r)
    rw [bar_nested,show (run P n).2 - 1 + p = m by omega] at hs
    have ht := hs.trans (exhaust hh _ hp p he hd l r)
    have hw := query_two P l (bar m r)
    rw [nil_z, nil_z] at hw
    simpa only [bar,z_succ,z_zero] using hw.trans ht

theorem ready_at (P : Program N) (S : Type) [Stack S] (n : ℕ) :
    Ready P S (run P n).2 :=
  ready fun _ h => answer P S _ ⟨n,h.le⟩

end Stability.Counter

