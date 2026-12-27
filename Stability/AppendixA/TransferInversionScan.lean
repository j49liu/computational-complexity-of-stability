import Stability.AppendixA.TransferPhysical

/-! # Inversion of a return scan on arbitrary tape tails

The marker was crossed on entry, so the stack of pending transfers ends
at that marker. The proof does not inspect either tape beyond the scan. -/
namespace Stability.Transfer

variable {Q I A : Type}

private theorem cons_eq {a b : Letter I A} {l r : Word I A}
    (h : Stream'.cons a l = Stream'.cons b r) : a = b ∧ l = r :=
  ⟨congrFun h 0,funext fun i => congrFun h (i+1)⟩

theorem Acts.left_inv {a b u : Letter I A} {l r : Word I A} {z : Tape I A}
    (h : Acts (.cross false a b) (Stream'.cons u l,r) z) : u = a ∧ z = (l,Stream'.cons b r) := by
  generalize he : (Stream'.cons u l,r) = x at h
  cases h with
  | left =>
    obtain ⟨h₁,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := cons_eq h₁
    exact ⟨rfl,rfl⟩

theorem Acts.right_inv {a b : Letter I A} {l r : Word I A} {z : Tape I A}
    (h : Acts (.cross true a b) (l,r) z) :
    ∃ s, r = Stream'.cons a s ∧ z = (Stream'.cons b l,s) := by
  cases h with
  | right => exact ⟨_,rfl,rfl⟩

variable [DecidableEq I] {g : Graph Q I A} {n : ℕ} {q t : Q}
  {l r : Word I A} {i : I} {p : Bool} {y : Tape I A}

/-- With each step back to the marker, one pending column is restored to
the right stack. The cut then returns to the left side of the marker. -/
theorem Run.finish {xs : List (Col I A)}
    (h : Run g n (.scan false q i p) (front xs (Stream'.cons .left l),r) (.base t) y) :
    ∃ k, k+xs.length+1 = n ∧
      Run g k (.base q) (l,Stream'.cons .left (front xs.reverse r)) (.base t) y := by
  induction xs generalizing n r with
  | nil =>
    cases h with
    | cons e a h =>
      cases e with
      | prev _ =>
        obtain ⟨e,_⟩ := a.left_inv
        cases e
      | exit _ =>
        obtain ⟨_,rfl⟩ := a.left_inv
        exact ⟨_,rfl,h⟩
  | cons c xs ih =>
    cases h with
    | cons e a h =>
      cases e with
      | prev _ =>
        obtain ⟨e,rfl⟩ := a.left_inv
        obtain rfl := Letter.col.inj e
        obtain ⟨k,hk,hp⟩ := ih h
        rw [List.reverse_cons,front_append,List.length_cons]
        exact ⟨k,by omega,hp⟩
      | exit _ =>
        obtain ⟨e,_⟩ := a.left_inv
        cases e

/-- A blank check crosses a single column and immediately restores it. -/
theorem Run.checked (h : Run g n (.top false q i) (l,r) (.base t) y) :
    ∃ (d : Col I A) (s : Word I A) (k : ℕ), d i = none ∧ r = Stream'.cons (.col d) s ∧ k+2 = n ∧
      Run g k (.scan false q i false) (l,r) (.base t) y := by
  cases h with
  | cons e a h =>
    cases e with
    | check hd =>
      obtain ⟨s,rfl,rfl⟩ := a.right_inv
      cases h with
      | cons e a h =>
        cases e with
        | restore _ =>
          obtain ⟨e,rfl⟩ := a.left_inv
          obtain rfl := Letter.col.inj e
          exact ⟨_,s,_,hd,rfl,rfl,h⟩

theorem Run.looked {d : Col I A}
    (h : Run g n (.bounce true q i) (Stream'.cons (.col d) l,r) (.base t) y) :
    ∃ k, k+1 = n ∧ Run g k (.top true q i) (l,Stream'.cons (.col d) r) (.base t) y := by
  cases h with
  | cons e a h =>
    cases e with
    | returnTop _ =>
      obtain ⟨e,rfl⟩ := a.left_inv
      obtain rfl := Letter.col.inj e
      exact ⟨_,rfl,h⟩

end Stability.Transfer
