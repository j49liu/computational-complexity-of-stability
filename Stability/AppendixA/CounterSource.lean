import Stability.AppendixA.CounterCompiler

/-! # Natural-number indices for the one-counter compiler

In a raw instruction (j,n), j is a zero-based target and n is the
zero-based denominator code. Values n < 4 encode d = n+1. Reducing
the second component modulo four makes the decoder total.
-/
namespace Stability.Counter
open Exchange

abbrev Source := List (ℕ × ℕ)

def compile (p : Source) : Program p.length :=
  fun i => (pc p.length (p.get i).1,⟨(p.get i).2%4,by omega⟩)

def act (j d : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  if q.2 % d = 0 then (j,q.2 + q.2/d) else (q.1+1,q.2)

def step (p : Source) (x : ℕ × ℕ) : ℕ × ℕ :=
  match p[x.1]? with
  | none => x
  | some (j,n) => act j (n%4+1) x

def pack (p : Source) (x : ℕ × ℕ) : Reg p.length := (pc p.length x.1,x.2)

theorem pack_step (p : Source) (x : ℕ × ℕ) :
    pack p (step p x) = tick (compile p) (pack p x) := by
  rcases x with ⟨i,c⟩
  by_cases hi : i < p.length
  · simp only [step,List.getElem?_eq_getElem hi,pack]
    rw [show pc p.length i = some ⟨i,hi⟩ by simp [pc,hi]]
    simp only [act,tick,compile,den,List.get_eq_getElem]
    split <;> simp_all
  · simp [pack,step,pc,hi,tick]

theorem pack_iter (p : Source) (n : ℕ) :
    pack p ((step p)^[n] (0,1)) = run (compile p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',pack_step,ih,run]

def Stops (p : Source) (x : ℕ × ℕ) := ∃ n, p.length ≤ ((step p)^[n] x).1

theorem halted (p : Source) {x : ℕ × ℕ} (h : p.length ≤ x.1) : step p x = x := by
  rw [step,List.getElem?_eq_none h]

theorem stops_iff (p : Source) : Stops p (0,1) ↔ Halts (compile p) := by
  unfold Stops Halts
  apply exists_congr
  intro n
  rw [← pack_iter,pack]
  simp only [pc]
  split <;> simp_all

def sourceMachine (p : Source) := machine (compile p)

theorem source_iff (p : Source) :
    (∃ u, PortWalk.Infinite (sourceMachine p).run u) ↔ ¬Stops p (0,1) :=
  (infinite_iff (compile p)).trans (not_congr (stops_iff p).symm)

theorem source_walk (p : Source) :
    let _ : Fintype (Binary.State (binary (compile p))) := (Binary.finite _).fintype
    (∃ z, PortWalk.TwoSided (sourceMachine p).ports.step z) ↔ ¬Stops p (0,1) :=
  (two_sided_iff (compile p)).trans (not_congr (stops_iff p).symm)

end Stability.Counter

