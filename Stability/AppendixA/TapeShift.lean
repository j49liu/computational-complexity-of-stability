import Mathlib

/-! # Moving the tape head

Each list begins at the cell adjacent to the head. Cells beyond
either list are blank, so explicit trailing blanks are allowed. -/
namespace Stability.Logical.TapeMachine

variable {A : Type*}

def read (b h : A) (w : Bool → List A) : ℤ → A
  | .ofNat 0 => h
  | .ofNat (n+1) => (w true)[n]?.getD b
  | .negSucc n => (w false)[n]?.getD b

@[simp] theorem read_zero (b h : A) (w : Bool → List A) : read b h w 0 = h := rfl

/-- Writing at the old head changes just the cell of relative
position zero in the old coordinates. -/
theorem read_shift (b h a : A) (w : Bool → List A) (d : Bool) (i : ℤ) :
    read b ((w d).head?.getD b) (fun e => if e = d then (w e).tail else a :: w e) i =
      if i + (if d then 1 else -1) = 0 then a else read b h w (i + (if d then 1 else -1)) := by
  rcases i with (_ | _ | n) | (_ | n) <;> cases d <;> simp [read, List.head?_eq_getElem?]
  all_goals try rw [ite_eq_right (by omega)]
  all_goals rfl

end Stability.Logical.TapeMachine
