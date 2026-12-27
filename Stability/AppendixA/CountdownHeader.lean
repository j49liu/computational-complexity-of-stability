import Stability.AppendixA.CounterUniversal
import Stability.AppendixA.UnaryRecord

/-! Lemma A.3. The universal predicate is tested with
a finite resource bound. A single unary word encodes the four integers. -/
namespace Stability.Countdown
open Unary


open Scalar.Machine Rates.Universal
abbrev Header := ℕ × ℕ × ℕ × ℕ

def Seen (j n t : ℕ) := BoundedTrace (Counter.instanceCode j (n-1)) t

theorem seen_iff (j n : ℕ) : (∃ t, Seen j n t) ↔ U j (n-1) :=
  (predicate_iff_exists_bound _).symm

def Good (u : Header) := 1 ≤ u.2.2.2 ∧ u.2.2.2 ≤ u.2.1 ∧ Seen u.1 u.2.1 u.2.2.1

instance (u : Header) : Decidable (Good u) := by unfold Good Seen; infer_instance

def pred (u : Header) : Header := (u.1,u.2.1,u.2.2.1,u.2.2.2-1)
def succ (u : Header) : Header := (u.1,u.2.1,u.2.2.1,u.2.2.2+1)

theorem succ_pred {u : Header} (h : Good u) : succ (pred u) = u := by
  simp [succ,pred,Nat.sub_add_cancel h.1]

def test (g : Header → ℕ) (x : ℕ) :=
  (readCode Header x).bind fun u => if Good u then some (g u) else none

def dec := test (fun u => writeCode (pred u))
def tag := test Prod.fst
def inc (x : ℕ) := (readCode Header x).map fun u => writeCode (succ u)

theorem test_iff {g : Header → ℕ} {x y : ℕ} : test g x = some y ↔
    ∃ u, x = writeCode u ∧ Good u ∧ g u = y := by
  simp only [test,Option.bind_eq_some_iff,read_iff]
  apply exists_congr
  intro u
  by_cases h : Good u <;> simp [h,eq_comm]

theorem inverse {u : Header} (h : Good u) :
    inc (writeCode (pred u)) = some (writeCode u) := by
  simp [inc,succ_pred h]

private theorem count_pr : Primrec (fun u : Header => u.2.2.2) :=
  Primrec.snd.comp (Primrec.snd.comp .snd)

private theorem time_pr : Primrec (fun u : Header => u.2.2.1) :=
  Primrec.fst.comp (Primrec.snd.comp .snd)

private theorem size_pr : Primrec (fun u : Header => u.2.1) := Primrec.fst.comp .snd

theorem good_pr : PrimrecPred Good :=
  (Primrec.nat_le.comp (.const 1) count_pr).and ((Primrec.nat_le.comp count_pr size_pr).and
    (boundedTrace_primrecRel.comp (Counter.instanceCode_pr.comp .fst
      (Primrec.nat_sub.comp size_pr (.const 1))) time_pr))

theorem test_pr {g : Header → ℕ} (h : Primrec g) : Primrec (test g) := by
  have he : Primrec (fun u : Header => if Good u then some (g u) else none) :=
    Primrec.ite good_pr (Primrec.option_some.comp h) (.const _)
  exact Primrec.option_bind (g := fun _ u => if Good u then some (g u) else none)
    (Primrec.decode₂ (α := Header)) (he.comp .snd).to₂

theorem tag_pr : Primrec tag := test_pr .fst

theorem dec_pr : Primrec dec :=
  test_pr (Primrec.encode.comp (Primrec.fst.pair (size_pr.pair
    (time_pr.pair (Primrec.nat_sub.comp count_pr (.const 1))))))

theorem inc_pr : Primrec inc := by
  have he : Primrec (fun u : Header => writeCode (succ u)) :=
    Primrec.encode.comp (Primrec.fst.pair (size_pr.pair (time_pr.pair
      (Primrec.succ.comp count_pr))))
  exact Primrec.option_map (g := fun _ u => writeCode (succ u))
    (Primrec.decode₂ (α := Header)) (he.comp .snd).to₂


end Stability.Countdown

