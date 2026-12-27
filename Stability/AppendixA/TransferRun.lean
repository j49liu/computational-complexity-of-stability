import Stability.AppendixA.TransferGraph
import Stability.Section04.Stack

/-! # Two infinite physical stacks and the finite control graph -/
namespace Stability.Transfer
open Stream'
variable {Q I A : Type}

abbrev Word (I A : Type) := Stream' (Letter I A)
abbrev Tape (I A : Type) := Word I A × Word I A

inductive Acts : Move I A → Tape I A → Tape I A → Prop
  | idle {x} : Acts .idle x x
  | right {a b l r} : Acts (.cross true a b) (l,cons a r) (cons b l,r)
  | left {a b l r} : Acts (.cross false a b) (cons a l,r) (l,cons b r)

theorem Acts.backward {m : Move I A} {x y} (h : Acts m x y) : Acts (reverse m) y x := by
  cases h with
  | idle => exact .idle
  | right => exact .left
  | left => exact .right

variable [DecidableEq I]

inductive Run (g : Graph Q I A) : ℕ → State Q I → Tape I A → State Q I → Tape I A → Prop
  | nil {q x} : Run g 0 q x q x
  | cons {q c r x y n s z} (e : Edge g q c r) (h : Acts c x y)
      (p : Run g n r y s z) : Run g (n+1) q x s z

variable {g : Graph Q I A} {n m : ℕ} {q r s : State Q I} {x y z : Tape I A}

theorem Run.append (h : Run g n q x r y) (k : Run g m r y s z) : Run g (m+n) q x s z := by
  induction h with
  | nil => exact k
  | cons e a _ ih => exact .cons e a (ih k)

theorem Run.backward (h : Run g n q x r y) :
    Run (converse g) n (reflect r) y (reflect q) x := by
  induction h with
  | nil => exact .nil
  | cons e a _ ih =>
    rw [Nat.add_comm]
    exact ih.append (.cons e.backward a.backward .nil)

def moveCode {b : ℕ} (f : Letter I A → Stack.Letter b) : Move I A → Stack.Move b
  | .idle => .idle
  | .cross d a c => .cross d (f a) (f c)

def tapeCode {b : ℕ} (f : Letter I A → Stack.Letter b) (x : Tape I A) (d : Bool) :
    Stack.Word b := if d then f ∘ x.2 else f ∘ x.1

omit [DecidableEq I] in
theorem Acts.matches {b : ℕ} (f : Letter I A → Stack.Letter b) {c : Move I A}
    (h : Acts c x y) : Stack.Matches (moveCode f c) (tapeCode f x) (tapeCode f y) := by
  have he (a : Letter I A) (l : Word I A) : f ∘ cons a l = Stack.cons (f a) (f ∘ l) := by
    funext i; cases i <;> rfl
  cases h with
  | idle => exact rfl
  | right => exact ⟨he _ _,he _ _⟩
  | left => exact ⟨he _ _,he _ _⟩

end Stability.Transfer
