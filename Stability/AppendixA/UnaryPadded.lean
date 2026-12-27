import Stability.AppendixA.UnaryClock
import Stability.AppendixA.UnaryPrimrec
import Stability.AppendixA.CounterPadding

/-! # A printable strictly increasing padded clock

A single additional bounded iteration makes the increment at (j,n)
dominate the entire budget at j+n. Its unary value can be produced by
a fixed algorithm in time linear in that value. -/
namespace Stability.Unary
open Logical Counter Counter.Print

theorem majorant {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ a : Budget, ∀ j n, f j n ≤ a.val (j+n) := by
  have h : Primrec (fun v : Vec 2 => f v.head v.tail.head) :=
    hf.comp .vector_head (Primrec.vector_head.comp .vector_tail)
  obtain ⟨F,hF,he,_⟩ := timed_computes_prim h 2 0 Fin.val (by decide) (fun i => i.isLt)
  obtain ⟨B,a,hF⟩ := hF
  obtain ⟨_,_,_,hF⟩ := hF B le_rfl
  refine ⟨a,fun j n => ?_⟩
  let s : Bank := fun i => if i = 0 then j else n
  have hs : Capped s (j+n) := by intro i; unfold s; split <;> omega
  have hv := (hF s _ hs).1 0
  simpa [he,inputs,s] using hv

namespace Budget

def grow (a : Budget) := ((a.cat tick.iter).plus3.plus3.plus3.plus3)
def padded (a : Budget) := a.grow.iter
def cost (a : Budget) (j n : ℕ) : ℕ :=
  a.padded.val (j+n) - if n = 0 then j+11 else a.padded.val (j+(n-1))+1

theorem first (a : Budget) (n : ℕ) :
    n+11+a.val n ≤ a.grow.val n := by
  have ht := tick.grows (a.val n + 1) (a.val n)
  have := a.progress n
  unfold grow
  simp only [plus3_val]
  change _ ≤ tick.val^[a.val n+1] (a.val n) + 3 + 3 + 3 + 3
  omega

theorem start (a : Budget) (n : ℕ) :
    n+11+a.val n ≤ a.padded.val n := by
  refine (a.first n).trans ?_
  have hi : id ≤ a.grow.val := fun k => Nat.le_of_succ_le (a.grow.progress k)
  exact Function.monotone_iterate_of_id_le hi (Nat.succ_le_succ (Nat.zero_le n)) n

theorem gap (a : Budget) (n : ℕ) :
    a.padded.val n+11+a.val (n+1) ≤ a.padded.val (n+1) := by
  have h := a.first (a.padded.val n)
  have h' := a.strict.monotone (a.padded.progress n)
  refine le_trans (by omega : _ ≤ a.grow.val (a.padded.val n)) ?_
  change _ ≤ a.grow.val^[n+1+1] (n+1)
  rw [Function.iterate_succ_apply']
  exact a.grow.strict.monotone ((a.grow.strict.monotone.iterate _)
    (Nat.le_succ n))

theorem cost_ge (a : Budget) (j n : ℕ) : a.val (j+n) ≤ a.cost j n := by
  cases n with
  | zero =>
    simpa only [cost,ite_true,add_zero] using
      (Nat.le_sub_of_add_le' (a.start j))
  | succ n =>
    simp only [cost,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,← Nat.add_assoc]
    have := a.gap (j+n)
    omega

theorem cost_pr (a : Budget) : Primrec₂ a.cost :=
  Primrec.nat_sub.comp (a.padded.primrec.comp Primrec.nat_add)
    (Primrec.ite (Primrec.eq.comp .snd (.const 0)) (Primrec.nat_add.comp .fst (.const 11))
      (Primrec.succ.comp (a.padded.primrec.comp (Primrec.nat_add.comp .fst
        (Primrec.nat_sub.comp .snd (.const 1))))))

theorem clock_eq (a : Budget) (j n : ℕ) :
    Padding.clock a.cost j n = a.padded.val (j+n) := by
  induction n with
  | zero =>
    simp [Padding.clock,cost]
    have := a.start j
    omega
  | succ n ih =>
    have ht : Padding.clock a.cost j (n+1) = Padding.clock a.cost j n + 1 + a.cost j (n+1) := by
      unfold Padding.clock; rw [Finset.sum_range_succ _ (n+1)]; omega
    rw [ht,ih]
    simp only [cost,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,← Nat.add_assoc]
    have := a.gap (j+n)
    omega

end Budget
end Stability.Unary
