import Stability.AppendixA.WordsBound

/-! # Deterministic machines with finitely many two-sided work tapes

Each tape is indexed relative to its head. A step reads the head
symbols and either updates a word port, writes and moves on one tape,
or stops. Port reads distinguish the empty word from every letter.
The output is the tuple of words left on the same ports at success. -/
namespace Stability.Logical.TapeMachine
variable {Q I T A : Type}

inductive Instruction (Q I T A : Type)
  | halt
  | take (i : I) (branch : Option A → Q)
  | give (i : I) (a : A) (next : Q)
  | work (t : T) (a : A) (right : Bool) (next : Q)

structure Machine (Q I T A : Type) where
  start : Q
  blank : A
  code : Q → (T → A) → Instruction Q I T A

abbrev J (I T : Type) := I ⊕ (T × Bool) ⊕ Unit
def ports (T : Type) (o : List I) : List (J I T) := o.map Sum.inl
def extend (T : Type) (x : I → List A) : J I T → List A := Sum.elim x (fun _ => [])

structure State (Q I T A : Type) where
  q : Q
  tape : T → ℤ → A
  words : I → List A

variable [DecidableEq I] [DecidableEq T]

def shift (v : ℤ → A) (a : A) (d : Bool) (i : ℤ) :=
  if i + (if d then 1 else -1) = 0 then a else v (i + (if d then 1 else -1))

def act (s : State Q I T A) : Instruction Q I T A → Option (State Q I T A)
  | .halt => none
  | .take i k => some ⟨k (s.words i).head?,s.tape,Function.update s.words i (s.words i).tail⟩
  | .give i a q => some ⟨q,s.tape,Function.update s.words i (a :: s.words i)⟩
  | .work t a d q => some ⟨q,Function.update s.tape t (shift (s.tape t) a d),s.words⟩

def step (M : Machine Q I T A) (s : State Q I T A) :=
  act s (M.code s.q (fun t => s.tape t 0))

def Runs (M : Machine Q I T A) : ℕ → State Q I T A → (I → List A) → Prop
  | 0, s, y => step M s = none ∧ y = s.words
  | n+1, s, y => ∃ u, step M s = some u ∧ Runs M n u y

def Machine.Computes (M : Machine Q I T A) (x y : I → List A) (n : ℕ) :=
  Runs M n ⟨M.start,fun _ _ => M.blank,x⟩ y

end Stability.Logical.TapeMachine
