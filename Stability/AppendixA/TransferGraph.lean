import Stability.AppendixA.Words

/-! # A finite graph of transfers implementing column access

Each data stack occupies a track in a common column alphabet. The two
copies of each scan are interchanged by reversing the logical program.
All pushes into one logical state share the same return scan. -/
noncomputable section
namespace Stability.Transfer

inductive Op (I A : Type)
  | idle
  | use (insert : Bool) (track : I) (letter : A)
  deriving Fintype

abbrev Graph (Q I A : Type) := Q → Op I A → Q → Prop

variable {Q I A : Type}

def rev : Op I A → Op I A
  | .idle => .idle
  | .use p i a => .use (!p) i a

@[simp] theorem rev_rev (c : Op I A) : rev (rev c) = c := by
  cases c <;> simp [rev]

def converse (g : Graph Q I A) : Graph Q I A := fun q c r => g r (rev c) q

@[simp] theorem converse_converse (g : Graph Q I A) : converse (converse g) = g := by
  funext q c r
  simp [converse]

inductive Different : Op I A → Op I A → Prop
  | pop (i : I) {a b : A} (hne : a ≠ b) : Different (.use false i a) (.use false i b)

def Branch (g : Graph Q I A) := ∀ ⦃q c r d s⦄, g q c r → g q d s →
  (c = d ∧ r = s) ∨ Different c d

abbrev Col (I A : Type) := I → Option A

open scoped Classical in
inductive Letter (I A : Type)
  | left | col (c : Col I A) | right
  deriving Fintype

inductive Move (I A : Type)
  | idle
  | cross (right : Bool) (read write : Letter I A)
  deriving Fintype

inductive State (Q I : Type)
  | base (q : Q)
  | scan (out : Bool) (q : Q) (track : I) (insert : Bool)
  | bounce (out : Bool) (q : Q) (track : I)
  | top (out : Bool) (q : Q) (track : I)
  deriving Fintype

def reflect : State Q I → State Q I
  | .base q => .base q
  | .scan b q i t => .scan (!b) q i t
  | .bounce b q i => .bounce (!b) q i
  | .top b q i => .top (!b) q i

def reverse : Move I A → Move I A
  | .idle => .idle
  | .cross b a c => .cross (!b) c a

@[simp] theorem reflect_reflect (q : State Q I) : reflect (reflect q) = q := by
  cases q <;> simp [reflect]

@[simp] theorem reverse_reverse (m : Move I A) : reverse (reverse m) = m := by
  cases m <;> simp [reverse]

open State Move Letter
variable [DecidableEq I]

def insert (c : Col I A) (i : I) (a : A) : Col I A := Function.update c i (some a)

inductive Edge (g : Graph Q I A) : State Q I → Move I A → State Q I → Prop
  | stay {q r} : g q .idle r → Edge g (.base q) .idle (.base r)
  | enter {q p i a r} : g q (.use p i a) r →
      Edge g (.base q) (.cross true left left) (.scan true q i p)
  | next {q p i c} : c i ≠ none →
      Edge g (.scan true q i p) (.cross true (.col c) (.col c)) (.scan true q i p)
  | look {q i c} : c i = none →
      Edge g (.scan true q i false) (.cross true (.col c) (.col c)) (.bounce true q i)
  | returnTop {q i c} : c i = none →
      Edge g (.bounce true q i) (.cross false (.col c) (.col c)) (.top true q i)
  | push {q i a r c} : g q (.use true i a) r → c i = none →
      Edge g (.scan true q i true) (.cross true (.col c) (.col (insert c i a))) (.top false r i)
  | pop {q i a r c} : g q (.use false i a) r → c i = none →
      Edge g (.top true q i) (.cross false (.col (insert c i a)) (.col c)) (.scan false r i true)
  | check {r i c} : c i = none →
      Edge g (.top false r i) (.cross true (.col c) (.col c)) (.bounce false r i)
  | restore {r i c} : c i = none →
      Edge g (.bounce false r i) (.cross false (.col c) (.col c)) (.scan false r i false)
  | prev {r p i c} : c i ≠ none →
      Edge g (.scan false r i p) (.cross false (.col c) (.col c)) (.scan false r i p)
  | exit {q p i a r} : g q (.use (!p) i a) r →
      Edge g (.scan false r i p) (.cross false left left) (.base r)

variable {g : Graph Q I A} {q r : State Q I} {m : Move I A}

theorem Edge.backward (h : Edge g q m r) :
    Edge (converse g) (reflect r) (reverse m) (reflect q) := by
  cases h with
  | stay h => exact .stay h
  | @enter q p i a r h =>
    have hv : converse g r (.use (!p) i a) q := by simp [converse,rev,h]
    exact .exit hv
  | next h => exact .prev h
  | look h => exact .restore h
  | returnTop h => exact .check h
  | push h he => exact .pop h he
  | pop h he => exact .push h he
  | check h => exact .returnTop h
  | restore h => exact .look h
  | prev h => exact .next h
  | @exit q p i a r h => exact .enter h

inductive Separate : Move I A → Move I A → Prop
  | read {d a b c e} (h : a ≠ b) : Separate (.cross d a c) (.cross d b e)

end Stability.Transfer
