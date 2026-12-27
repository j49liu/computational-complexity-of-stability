import Stability.AppendixA.UnaryTime

/-! # The copy primitive for displaying a time bound

Spreading one unary register to two others takes five edges per letter.
Restoring the first copy takes three more edges per letter. -/
namespace Stability.Unary
open Logical Logical.Algorithm Counter

variable {Q : Type} {m i j k : ℕ} {f : Bank → Bank}

theorem spread_run (u : Algo Q m) (t : ℕ)
    (h : ∀ s, u.Runs t (store m s) (store m (f s)))
    (hi : i < m) (d : Bank) (hd : d i = 0)
    (he : ∀ s j, f s j = s j + d j) (s : Bank) :
    (loop ⟨i,hi⟩ u).Runs ((t+2)*s i+3) (store m s) (store m (spread i d s)) := by
  apply Through.enter
  generalize e : s i = n
  induction n generalizing s with
  | zero =>
    have hx : spread i d s = s := by
      funext j
      by_cases hj : j = i <;> simp [spread,hj,e]
    rw [hx,Nat.mul_zero]
    exact Through.finish _ _ e
  | succ n ih =>
    have heq : spread i d (f (down i s)) = spread i d s := by
      funext j
      by_cases hj : j = i
      · simp [spread,hj]
      simp only [spread,hj,ite_false,he,hd,add_zero,down_same,down_other hj]
      rw [add_assoc,add_comm (d j) _,← Nat.mul_succ,show (s i - 1).succ = s i by omega]
    have hv := ih (f (down i s)) (by rw [he,hd,down_same,e];omega)
    rw [heq] at hv
    rw [show (t+2)*n.succ+2 = ((t+2)*n+2)+1+t+1 by rw [Nat.mul_succ];omega]
    exact Through.more (by omega) (h _) hv

def addOne (i : Fin m) : Algo Bool m := single (.push i (some ()))

theorem addOne_run (hi : i < m) (s : Bank) :
    (addOne ⟨i,hi⟩).Runs 1 (store m s) (store m (bump i s)) :=
  Runs.single (push_eq _ _)

theorem duplicate_run (hi : i < m) (hj : j < m) (hk : k < m)
    (hij : i ≠ j) (hik : i ≠ k) (s : Bank) :
    (loop ⟨i,hi⟩ ((addOne ⟨j,hj⟩).seq (addOne ⟨k,hk⟩))).Runs (5*s i+3)
      (store m s) (store m (spread i (fun l => digit j l + digit k l) s)) :=
  spread_run (f := fun s => bump k (bump j s)) _ 3
    (fun s => (addOne_run hj s).seq (addOne_run hk _)) hi _
    (by simp [digit,hij,hik]) (fun s l => by simp only [bump_apply,add_assoc]) s

theorem pour_run (hi : i < m) (hj : j < m) (hij : i ≠ j) (s : Bank) :
    (loop ⟨i,hi⟩ (addOne ⟨j,hj⟩)).Runs (3*s i+3)
      (store m s) (store m (spread i (digit j) s)) :=
  spread_run _ 1 (addOne_run hj) hi _ (by simp [digit,hij]) (fun s l => bump_apply j s l) s

def clone (i j k : Fin m) :=
  (loop i ((addOne j).seq (addOne k))).seq (loop k (addOne i))

theorem clone_run (hi : i < m) (hj : j < m) (hk : k < m)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (s : Bank)
    (hsj : s j = 0) (hsk : s k = 0) :
    (clone ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).Runs (8*s i+7)
      (store m s) (store m (Function.update s j (s i))) := by
  let d := fun l => digit j l + digit k l
  have hu := (duplicate_run hi hj hk hij hik s).seq (pour_run hk hi hik.symm (spread i d s))
  have h₁ : spread i d s k = s i := by simp [d,spread,digit,hjk.symm,hik.symm,hsk]
  have h₂ : spread k (digit i) (spread i d s) = Function.update s j (s i) := by
    funext l
    by_cases hlk : l = k
    · subst l; simp [spread,hjk.symm,hsk]
    by_cases hlj : l = j
    · subst l; simp [d,spread,digit,hij.symm,hjk,hsj]
    by_cases hli : l = i
    · subst l; rw [spread,ite_eq_right hik,h₁]; simp [digit,spread,hij]
    simp [d,spread,digit,hlk,hlj,hli]
  change (clone ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩).Runs (3 * spread i d s k + 3 + 1 + (5*s i+3))
      (store m s) (store m (spread k (digit i) (spread i d s))) at hu
  rw [h₁,h₂,show 3 * s i + 3 + 1 + (5*s i+3) = 8*s i+7 by omega] at hu
  exact hu

end Stability.Unary
