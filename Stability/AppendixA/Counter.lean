import Stability.AppendixA.FiniteBounds

/-! # A one-counter program and a finite exchange table

Instruction i carries a jump target and a denominator d in {1,2,3,4}.
When d divides the positive counter c, the new counter is c+c/d.
Otherwise control advances without changing c. A missing target halts.

The exchange simulation follows Dudenhefner's CM1_to_SMX construction.
Finite types replace the lists of indexed instructions and scans. The failed
test enters its return scan immediately. A saved scan is a fixed-length
binary word, and all transitions preserve the total length of both stacks.
-/
namespace Stability.Counter
open Exchange

variable {N : ℕ}

abbrev PC (N : ℕ) := Option (Fin N)
abbrev Program (N : ℕ) := Fin N → PC N × Fin 4
abbrev Reg (N : ℕ) := PC N × ℕ

def pc (N i : ℕ) : PC N := if h : i < N then some ⟨i,h⟩ else none

def den (P : Program N) (i : Fin N) := (P i).2.val + 1

def tick (P : Program N) : Reg N → Reg N
  | (none,c) => (none,c)
  | (some i,c) =>
    if c % den P i = 0 then ((P i).1,c + c / den P i) else (pc N (i.val+1),c)

def run (P : Program N) : ℕ → Reg N
  | 0 => (pc N 0,1)
  | n+1 => tick P (run P n)

def Halts (P : Program N) := ∃ n, (run P n).1 = none

theorem den_pos (P : Program N) (i : Fin N) : 0 < den P i := Nat.succ_pos _

theorem den_le (P : Program N) (i : Fin N) : den P i ≤ 4 := (P i).2.isLt

theorem tick_ge (P : Program N) (x : Reg N) : x.2 ≤ (tick P x).2 := by
  rcases x with ⟨_|i,c⟩
  · exact le_rfl
  simp only [tick]
  split <;> simp

theorem monotone (P : Program N) : Monotone (fun n => (run P n).2) :=
  monotone_nat_of_le_succ fun n => tick_ge P (run P n)

theorem positive (P : Program N) (n : ℕ) : 0 < (run P n).2 :=
  (show 1 ≤ (run P n).2 from monotone P (Nat.zero_le n))

theorem div_eq {m d : ℕ} (h : m % d = 0) : m / d * d = m :=
  (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h))

def rank (x : Reg N) := x.2 * (N+1) + x.1.elim N Fin.val

theorem rank_lt (P : Program N) (x : Reg N) (hx : x.1 ≠ none) (hp : 0 < x.2) :
    rank x < rank (tick P x) := by
  rcases x with ⟨_|i,c⟩
  · exact (hx rfl).elim
  change 0 < c at hp
  simp only [tick]
  split
  next h =>
    have he := div_eq h
    have hd : 0 < c / den P i := Nat.pos_of_ne_zero fun hz => by simp [hz] at he;omega
    have hm := Nat.mul_le_mul_right (N+1) hd
    simp only [rank,Option.elim_some,add_mul]
    omega
  next =>
    simp only [rank,Option.elim_some,pc]
    split <;> simp [i.isLt]

theorem ranks (P : Program N) (h : ¬Halts P) :
    StrictMono (fun n => rank (run P n)) :=
  strictMono_nat_of_lt_succ fun n =>
    rank_lt P (run P n) (fun hn => h ⟨n,hn⟩) (positive P n)

theorem unbounded (P : Program N) (h : ¬Halts P) (C : ℕ) : ∃ n, C ≤ (run P n).2 := by
  let n := C*(N+1)
  refine ⟨n,?_⟩
  have he := (ranks P h).id_le n
  have hp : (run P n).1.elim N Fin.val ≤ N := by
    cases (run P n).1 with
    | none => exact le_rfl
    | some i => exact i.isLt.le
  change C*(N+1) ≤ (run P n).2*(N+1) + (run P n).1.elim N Fin.val at he
  by_contra! hn
  have hh := Nat.mul_le_mul_right (N+1) hn
  rw [Nat.succ_mul] at hh
  omega

inductive Tag (N : ℕ)
  | test (i : Fin N)
  | back (i : Fin N)
  | more (i : Fin N)
  | ok (i : Fin N)
  | bad
  | exit
  deriving Fintype, DecidableEq

inductive State (N : ℕ)
  | exec (i : PC N)
  | inc (i : Fin N)
  | check (i : Fin N)
  | good (i : Fin N)
  | fail
  | ask
  | done
  | scan (t : Tag N)
  deriving Fintype, DecidableEq

def Tag.number : Tag N → ℕ
  | .test i => 4*i.val
  | .back i => 4*i.val+1
  | .more i => 4*i.val+2
  | .ok i => 4*i.val+3
  | .bad => 4*N
  | .exit => 4*N+1

theorem Tag.number_inj : Function.Injective (Tag.number (N := N)) := by
  rintro (_|_|_|_|_|_) (_|_|_|_|_|_) h <;> simp [Tag.number,Fin.ext_iff] at * <;> omega

def width (N : ℕ) := 4*N+6

theorem Tag.room (t : Tag N) : t.number + 2 ≤ width N := by
  cases t <;> simp [Tag.number,width] <;> omega

def Tag.stride (P : Program N) : Tag N → ℕ
  | .test i => den P i
  | _ => 1

theorem Tag.legal (P : Program N) (t : Tag N) :
    0 < t.stride P ∧ t.stride P < width N := by
  cases t <;> simp [stride,den,width];omega

def Tag.finish (P : Program N) (m : ℕ) : Tag N → State N
  | .test i => if m % den P i = 0 then .inc i else .scan (.back i)
  | .back i => .exec (pc N (i.val+1))
  | .more i => .check i
  | .ok i => .good i
  | .bad => .fail
  | .exit => .done

inductive Inst (N : ℕ)
  | enter (i : Fin N)
  | jump (i : Fin N)
  | group (i : Fin N)
  | grow (i : Fin N) (b : Bool)
  | success (i : Fin N)
  | failure
  | save (t : Tag N)
  | short (t : Tag N) (m : Fin (width N))
  | restore (t : Tag N)
  | empty
  | singleton
  | search
  deriving Fintype, DecidableEq

def zeros (n : ℕ) := List.replicate n false

def memory (t : Tag N) : Bits :=
  true :: (zeros t.number ++ true :: zeros (width N - (t.number+2)))

@[simp] theorem len_z (n : ℕ) : (zeros n).length = n := List.length_replicate

@[simp] theorem memory_length (t : Tag N) : (memory t).length = width N := by
  simp [memory]; have := t.room; omega

def table (P : Program N) : Table (Inst N) (State N)
  | .enter i => ⟨.exec (some i),.scan (.test i),[true],[false],[true],[false],false⟩
  | .jump i => ⟨.inc i,.exec (P i).1,[],[true],[],[true],true⟩
  | .group i => ⟨.inc i,.scan (.more i),[],zeros (den P i),zeros (P i).2.val,[true],true⟩
  | .grow i b => ⟨.check i,.scan (if b then .bad else .ok i),[true,b],[],[true],[false],false⟩
  | .success i => ⟨.good i,.inc i,[true],[],[],[false],true⟩
  | .failure => ⟨.fail,.scan .exit,[true],[],[],[false],true⟩
  | .save t => ⟨.scan t,.ask,[],zeros (width N),memory t,[],true⟩
  | .short t m => ⟨.scan t,t.finish P m.val,[],zeros m.val ++ [true],zeros m.val,[true],true⟩
  | .restore t => ⟨.done,.scan t,memory t,[],zeros (t.stride P),zeros (width N - t.stride P),false⟩
  | .empty => ⟨.ask,.done,[true],[true],[true],[true],true⟩
  | .singleton => ⟨.ask,.done,[false,true],[true],[false,true],[true],true⟩
  | .search => ⟨.ask,.exec (pc N 0),[false,false],[true],[false,true],[true],true⟩

theorem balanced (P : Program N) (j : Inst N) : Exchange.Balanced (table P j) := by
  cases j <;> simp [table,Exchange.Balanced,den]
  next t => have := Tag.legal P t; omega

end Stability.Counter

