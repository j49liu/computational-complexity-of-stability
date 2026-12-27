import Stability.AppendixA.Logical

/-!
# Logging a deterministic program

Each ordinary step uses a private intermediate control. Recording its source,
instruction and target makes every merge reversible. Projection forgets both
the log and the untouched bank of stacks.
-/

namespace Stability.Logical

open Cmd

variable {I A H Q : Type}

inductive Slot (I : Type)
  | bank (side : Bool) (i : I)
  | temp
  deriving DecidableEq, Fintype

open Slot

structure Algorithm (Q I A : Type) where
  edge : Graph Q I A Empty
  start : Q
  stop : Q
  first : ∀ ⦃q c⦄, ¬edge q c start
  last : ∀ ⦃c q⦄, ¬edge stop c q
  branch : Local edge

abbrev Token (Q I A : Type) := Q × Cmd I A Empty × Q
abbrev Control (Q I A : Type) := Q ⊕ Token Q I A

def embed (b : Bool) : Cmd I A Empty → Cmd (Slot I) A H
  | idle => idle
  | pop i a => pop (bank b i) a
  | push i a => push (bank b i) a
  | record e | erase e => nomatch e

def pack (b : Bool) (x w : I → List A) (t : List A) : Slot I → List A
  | bank d i => if d = b then x i else w i
  | temp => t

@[simp] theorem pack_get (b : Bool) (x w : I → List A) (t : List A) (i : I) :
    pack b x w t (bank b i) = x i := by simp [pack]

@[simp] theorem pack_other (b : Bool) (x w : I → List A) (t : List A) (i : I) :
    pack b x w t (bank (!b) i) = w i := by cases b <;> rfl

@[simp] theorem pack_flip (b : Bool) (x w : I → List A) (t : List A) :
    pack (!b) x w t = pack b w x t := by
  funext i
  cases i with
  | bank d i => cases d <;> cases b <;> rfl
  | temp => rfl

namespace Algorithm
variable (f : Algorithm Q I A) (b : Bool) (code : Token Q I A ↪ H)

inductive Log : Graph (Control Q I A) (Slot I) A H
  | step {p a q} (e : f.edge p a q) : Log (.inl p) (embed b a) (.inr (p,a,q))
  | save {p a q} (e : f.edge p a q) : Log (.inr (p,a,q)) (record (code (p,a,q))) (.inl q)

private theorem branch_log : Local (f.Log b code) := by
  intro q a r c s u v
  cases u <;> cases v
  · rename_i _ _ h _ _ k
    rcases f.branch h k with ⟨rfl,rfl⟩ | hn
    · exact .inl ⟨rfl,rfl⟩
    · cases hn with
      | data i hn => exact .inr (.data (bank b i) hn)
      | history hn => exact (hn (Subsingleton.elim _ _)).elim
  · exact .inl ⟨rfl,rfl⟩

private theorem merge_log : Local (Rev (f.Log b code)) := by
  intro q a r c s u v
  unfold Rev at u v
  generalize ha : back a = a' at u
  generalize hc : back c = c' at v
  replace ha := congrArg back ha
  replace hc := congrArg back hc
  simp only [back_back] at ha hc
  subst a; subst c
  cases u <;> cases v
  · exact .inl ⟨rfl,rfl⟩
  · rename_i p a q _ p' a' _
    by_cases h : (p,a,q) = (p',a',q)
    · rw [h]; exact .inl ⟨rfl,rfl⟩
    · exact .inr (.history (fun e => h (code.injective e)))

def logged : Block (Control Q I A) (Slot I) A H where
  edge := f.Log b code
  start := .inl f.start
  stop := .inl f.stop
  first := by intro q a h; cases h; exact f.first ‹_›
  last := by intro a q h; cases h; exact f.last ‹_›
  branch := f.branch_log b code
  merge := f.merge_log b code

variable [DecidableEq I]

theorem pack_put (x w : I → List A) (t : List A) (i : I) (a : A) :
    pack b (put x i a) w t = put (pack b x w t) (bank b i) a := by
  funext j
  cases j with
  | temp => simp [pack]
  | bank d j =>
    by_cases hb : d = b
    · subst d
      by_cases hi : j = i
      · subst j; simp
      · simp [hi]
    · simp [pack,hb]

theorem embed_acts {c : Cmd I A Empty} {x y : Mem I A Empty}
    (h : Acts c x y) (w : I → List A) (t : List A) (l : List H) :
    Acts (embed b c) (pack b x.1 w t,l) (pack b y.1 w t,l) := by
  cases c <;> simp only [Acts] at h
  · rw [h]; rfl
  · rw [h]; simp [Acts,embed,pack_put]
  · rw [h]; simp [Acts,embed,pack_put]
  · contradiction
  · contradiction

variable {f}

theorem log_run {p q n x y} (a : Run f.edge n p x q y) (l : List H) :
    ∃ l' : List H, ∀ (w : I → List A) (t : List A),
      Run (f.Log b code) (2*n) (.inl p) (pack b x.1 w t,l)
        (.inl q) (pack b y.1 w t,l') := by
  induction a generalizing l with
  | nil => exact ⟨l, fun _ _ => .nil⟩
  | @cons p c r x y n q z e h _ ih =>
    obtain ⟨l',hl⟩ := ih (code (p,c,r) :: l)
    refine ⟨l', fun w t => ?_⟩
    rw [Nat.mul_succ]
    exact .cons (.step e) (embed_acts b h w t l) (.cons (.save e) rfl (hl w t))

def read (x : Mem (Slot I) A H) : Mem I A Empty := (fun i => x.1 (bank b i), [])

private theorem read_put (x : Mem (Slot I) A H) (i : I) (a : A) :
    read b (put x.1 (bank b i) a,x.2) = (put (read b x).1 i a, []) := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h : j = i
  · subst j; simp [read]
  · simp [read,h]

theorem project {c : Cmd I A Empty} {x y : Mem (Slot I) A H}
    (h : Acts (embed b c) x y) : Acts c (read b x) (read b y) := by
  cases c <;> simp only [Acts,embed] at h
  · rw [h]; rfl
  · rw [h]; exact read_put b _ _ _
  · rw [h]; exact read_put b _ _ _
  · contradiction
  · contradiction

variable {b code}

theorem unlog {p q n x y}
    (a : Run (f.Log b code) n (.inl p) x (.inl q) y) :
    ∃ m, Run f.edge m p (read b x) q (read b y) := by
  induction n using Nat.strong_induction_on generalizing p x with
  | h n ih =>
    cases a with
    | nil => exact ⟨_,.nil⟩
    | cons e h s =>
      cases e with
      | step e =>
        cases s with
        | cons e' k t =>
          cases e' with
          | save =>
            simp only [Acts] at k
            subst_vars
            obtain ⟨m,u⟩ := ih _ (by omega) t
            exact ⟨_,.cons e (project b h) u⟩

end Algorithm
end Stability.Logical
