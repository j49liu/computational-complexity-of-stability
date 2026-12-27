import Stability.AppendixA.CounterPair

/-! # Multiplication and conditional division by any fixed positive integer

The second register accumulates the quotient. An unsuccessful attempt
to subtract the divisor restores every unit in the partial group.
-/
namespace Stability.Counter

def addToA (n : ℕ) (s : Pair) : Pair := (s.1+n,s.2)
def addToB (n : ℕ) (s : Pair) : Pair := (s.1,s.2+n)

theorem addA_many (n : ℕ) : Action pair (addToA n) := by
  induction n with
  | zero => exact pair_id
  | succ n ih => exact ih.seq pair_incA

theorem addB_many (n : ℕ) : Action pair (addToB n) := by
  induction n with
  | zero => exact pair_id
  | succ n ih => exact ih.seq pair_incB

def drainB (n : ℕ) (s : Pair) : Pair := (s.1+n*s.2,0)

theorem drainB_action (n : ℕ) : Action pair (drainB n) := by
  apply pair_decB.loop (addA_many n)
  rintro ⟨a,b⟩
  induction b generalizing a with
  | zero => exact .stop (by simp [subB,drainB])
  | succ b ih =>
    refine .more (u := (a,b)) (by simp [subB]) ?_
    simpa [addToA,drainB,mul_add,add_assoc,add_comm,add_left_comm] using ih (a+n)

def drainA (n : ℕ) (s : Pair) : Pair := (0,s.2+n*s.1)

theorem drainA_action (n : ℕ) : Action pair (drainA n) := by
  apply pair_decA.loop (addB_many n)
  rintro ⟨a,b⟩
  induction a generalizing b with
  | zero => exact .stop (by simp [subA,drainA])
  | succ a ih =>
    refine .more (u := (a,b)) (by simp [subA]) ?_
    simpa [addToB,drainA,mul_add,add_assoc,add_comm,add_left_comm] using ih (b+n)

def groupA (n : ℕ) (s : Pair) : Bool × Pair :=
  if n ≤ s.1 then (true,s.1-n,s.2) else (false,s)

theorem groupA_test (n : ℕ) : Can pair (groupA n) := by
  induction n with
  | zero =>
    have : groupA 0 = fun s => (true,id s) := by funext s; simp [groupA]
    rw [this]
    exact pair_id
  | succ n ih =>
    have ht := (Can.branch pair_decA (ih.branch pair_id (Can.flip pair_incA)) (Can.flip pair_id))
    convert ht using 1
    funext s
    rcases s with ⟨_|a,b⟩
    · simp [groupA,subA]
    by_cases ha : n ≤ a
    · simp [groupA,subA,ha]
    · simp [groupA,subA,ha,addA]

def quotient (n : ℕ) (s : Pair) : Pair := (s.1%n,s.2 + s.1/n)

theorem quotient_action {n : ℕ} (hn : 0 < n) : Action pair (quotient n) := by
  apply (groupA_test n).loop pair_incB
  rintro ⟨a,b⟩
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases h : n ≤ a
    · refine .more (u := (a-n,b)) (by simp [groupA,h]) ?_
      simpa only [addB,quotient,Nat.mod_eq_sub_mod h,Nat.div_eq_sub_div hn h,
        add_assoc,add_comm,add_left_comm] using ih (a-n) (by omega) (b+1)
    · exact .stop (by simp [groupA,quotient,h,Nat.mod_eq_of_lt (lt_of_not_ge h),
        Nat.div_eq_of_lt (lt_of_not_ge h)])

def tryDivide (n : ℕ) (s : Pair) : Bool × Pair :=
  if n ∣ s.1 then (true,s.2 + s.1/n,0) else (false,s.1 + n*s.2,0)

theorem tryDivide_test {n : ℕ} (hn : 0 < n) : Can pair (tryDivide n) := by
  have h := (quotient_action hn).next (pair_decA.branch
    (Can.flip (pair_incA.seq (drainB_action n))) (drainB_action 1))
  convert h using 1
  funext s
  rcases s with ⟨a,b⟩
  by_cases ha : n ∣ a
  · simp [tryDivide,quotient,ha,Nat.mod_eq_zero_of_dvd ha,subA,drainB]
  · have hp := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ha)
    simp [tryDivide,quotient,ha,hp,subA,drainB,addA,Nat.sub_add_cancel hp,mul_add]
    have := Nat.mod_add_div a n
    omega

end Stability.Counter
