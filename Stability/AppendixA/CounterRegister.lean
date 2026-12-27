import Stability.AppendixA.CounterDivision

/-! # Arbitrarily many named registers

The first counter stores a prime product, the other is scratch.
The simulation relation only requires representing states used on a run.
-/

namespace Stability.Counter

abbrev Bank := ℕ → ℕ

noncomputable def prime (i : ℕ) := Nat.nth Nat.Prime i

noncomputable def bank (a : ℕ) : Bank := fun i => a.factorization (prime i)

def holds (s : Bank) (z : Pair) := 0 < z.1 ∧ z.2 = 0 ∧ bank z.1 = s
def registers (s : Bank) (c : ℕ) := ∃ z, holds s z ∧ pair z c

def bump (i : ℕ) (s : Bank) : Bank := Function.update s i (s i + 1)
def down (i : ℕ) (s : Bank) : Bank := Function.update s i (s i - 1)
def dec (i : ℕ) (s : Bank) := (decide (0 < s i),down i s)

theorem bump_same (i : ℕ) (s : Bank) : bump i s i = s i + 1 := Function.update_self ..
theorem bump_other {i j : ℕ} (h : j ≠ i) (s : Bank) : bump i s j = s j :=
  Function.update_of_ne h ..
theorem down_same (i : ℕ) (s : Bank) : down i s i = s i - 1 := Function.update_self ..
theorem down_other {i j : ℕ} (h : j ≠ i) (s : Bank) : down i s j = s j :=
  Function.update_of_ne h ..

theorem down_zero {i : ℕ} {s : Bank} (h : s i = 0) : down i s = s := by
  rw [down,show s i - 1 = s i by omega,Function.update_eq_self]

theorem down_bump (i : ℕ) (s : Bank) : down i (bump i s) = s := by
  funext j
  by_cases h : j = i
  · subst j
    simp [down_same,bump_same]
  rw [down_other h,bump_other h]

theorem prime_ok (i : ℕ) : Nat.Prime (prime i) := Nat.prime_nth_prime i

theorem prime_inj : Function.Injective prime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective

theorem bank_mul {a : ℕ} (ha : 0 < a) (i : ℕ) :
    bank (prime i * a) = bump i (bank a) := by
  funext j
  have hp := prime_ok i
  by_cases h : j = i
  · subst j
    simp [bump_same,bank,Nat.factorization_mul hp.ne_zero ha.ne',hp.factorization,add_comm]
  rw [bump_other h]
  simp [bank,Nat.factorization_mul hp.ne_zero ha.ne',hp.factorization,
    prime_inj.ne (Ne.symm h)]

theorem reg_id : Action registers id :=
  Can.lift pair_id holds fun _ _ hs => ⟨rfl,hs⟩

theorem reg_inc (i : ℕ) : Action registers (bump i) := by
  apply Can.lift ((drainA_action (prime i)).seq (drainB_action 1)) holds
  rintro _ ⟨a,b⟩ ⟨ha,hb,rfl⟩
  change b = 0 at hb
  subst b
  have hp := (prime_ok i).pos
  change 0 < a at ha
  simp [holds,drainA,drainB,Nat.mul_pos hp ha,bank_mul ha]

theorem reg_dec (i : ℕ) : Can registers (dec i) := by
  have hp := prime_ok i
  apply Can.lift (tryDivide_test hp.pos) holds
  rintro _ ⟨a,b⟩ ⟨ha,hb,rfl⟩
  change b = 0 at hb
  subst b
  change 0 < a at ha
  have hd : prime i ∣ a ↔ 0 < bank a i := hp.dvd_iff_one_le_factorization ha.ne'
  by_cases h : prime i ∣ a
  · have ht := hd.mp h
    have hg : 0 < a / prime i := Nat.div_pos (Nat.le_of_dvd ha h) hp.pos
    have he : down i (bank a) = bank (a/prime i) := by
      have hx := bank_mul hg i
      rw [Nat.mul_div_cancel' h] at hx
      rw [hx,down_bump]
    simp [dec,tryDivide,h,ht,holds,hg,he]
  · have ht : bank a i = 0 := Nat.eq_zero_of_not_pos (mt hd.mpr h)
    simp [dec,tryDivide,h,holds,ha,ht,down_zero ht]

def loaded (x : ℕ) : Bank := fun i => if i = 0 then x else 0

theorem loaded_ok (x : ℕ) : registers (loaded x) (2^(2^x)) := by
  refine ⟨(2^x,0),⟨by dsimp;positivity,rfl,?_⟩,0,by simp [fuel]⟩
  have h0 : prime 0 = 2 := Nat.nth_prime_zero_eq_two
  change bank (2^x) = loaded x
  funext i
  by_cases hi : i = 0
  · subst i
    simp [loaded,bank,h0,Nat.factorization_pow,Nat.prime_two.factorization]
  have hu : prime i ≠ 2 := fun e => hi (prime_inj (e.trans h0.symm))
  simp [loaded,hi,bank,Nat.factorization_pow,Nat.prime_two.factorization,
    hu]

end Stability.Counter
