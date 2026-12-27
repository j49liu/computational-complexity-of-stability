import Stability.AppendixA.TransferUnique

/-! # A complete access to one track of an arbitrary physical tape -/
namespace Stability.Transfer
open Stream' (cons)
variable {I A : Type} [DecidableEq I]

def Writes (i : I) (a : A) (x y : Tape I A) :=
  ∃ (xs : List (Col I A)) (c d : Col I A) (l r : Word I A),
    (∀ w ∈ xs, w i ≠ none) ∧ c i = none ∧ d i = none ∧
      x = (l,cons .left (front xs (cons (.col c) (cons (.col d) r)))) ∧
      y = (l,cons .left (front xs (cons (.col (insert c i a)) (cons (.col d) r))))

def Physical (u : Op I A) (x y : Tape I A) : Prop :=
  match u with
  | .idle => y = x
  | .use true i a => Writes i a x y
  | .use false i a => Writes i a y x

end Stability.Transfer
