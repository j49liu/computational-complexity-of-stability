import Mathlib

/-!
# Logical stack programs (Appendix A)

There are finitely many data stacks and one history stack. Their alphabets
may differ. The semantics allows a bottom symbol to be popped and restored.
A reversed step exchanges the two configurations, including every stack.
-/

namespace Stability.Logical

variable {I A H Q R : Type}

inductive Cmd (I A H : Type)
  | idle
  | push (i : I) (a : A)
  | pop (i : I) (a : A)
  | record (h : H)
  | erase (h : H)
  deriving Fintype

abbrev Mem (I A H : Type) := (I → List A) × List H

open Cmd

def back : Cmd I A H → Cmd I A H
  | idle => idle
  | push i a => pop i a
  | pop i a => push i a
  | record h => erase h
  | erase h => record h

@[simp] theorem back_back (a : Cmd I A H) : back (back a) = a := by cases a <;> rfl

/-- All alternatives must be pops of different symbols from one stack. -/
inductive Split : Cmd I A H → Cmd I A H → Prop
  | data (i : I) {a b : A} (hne : a ≠ b) : Split (pop i a) (pop i b)
  | history {a b : H} (hne : a ≠ b) : Split (erase a) (erase b)

variable [DecidableEq I]

def put (x : I → List A) (i : I) (a : A) : I → List A :=
  Function.update x i (a :: x i)

@[simp] theorem put_at (x : I → List A) (i : I) (a : A) : put x i a i = a :: x i := by
  simp [put]

@[simp] theorem put_away (x : I → List A) {i j : I} (h : i ≠ j) (a : A) :
    put x j a i = x i := Function.update_of_ne h _ _

theorem put_inj {x y : I → List A} {i : I} {a b : A}
    (e : put x i a = put y i b) : a = b ∧ x = y := by
  have he : a = b ∧ x i = y i := by simpa using congrFun e i
  refine ⟨he.1, funext fun j => ?_⟩
  by_cases h : j = i
  · subst j; exact he.2
  simpa [h] using congrFun e j

def Acts (c : Cmd I A H) (x y : Mem I A H) : Prop :=
  match c with
  | idle => y = x
  | push i a => y = (put x.1 i a, x.2)
  | pop i a => x = (put y.1 i a, y.2)
  | record h => y = (x.1, h :: x.2)
  | erase h => x = (y.1, h :: y.2)

@[simp] theorem acts_back {c : Cmd I A H} {x y : Mem I A H} :
    Acts (back c) x y ↔ Acts c y x := by
  cases c <;> simp [back, Acts, eq_comm]

theorem Acts.det {c : Cmd I A H} {x y z : Mem I A H}
    (hy : Acts c x y) (hz : Acts c x z) : y = z := by
  cases c <;> simp only [Acts] at hy hz
  · exact hy.trans hz.symm
  · exact hy.trans hz.symm
  · have e := Prod.mk.inj (hy.symm.trans hz)
    exact Prod.ext (put_inj e.1).2 e.2
  · exact hy.trans hz.symm
  · have e := Prod.mk.inj (hy.symm.trans hz)
    exact Prod.ext e.1 (List.cons.inj e.2).2

theorem Split.excludes {a b : Cmd I A H} {x y z : Mem I A H}
    (h : Split a b) (hy : Acts a x y) (hz : Acts b x z) : False := by
  cases h with
  | data _ hn => exact hn (put_inj (Prod.mk.inj (hy.symm.trans hz)).1).1
  | history hn => exact hn (List.cons.inj (Prod.mk.inj (hy.symm.trans hz)).2).1

abbrev Graph (Q I A H : Type) := Q → Cmd I A H → Q → Prop

def Rev (g : Graph Q I A H) : Graph Q I A H := fun q c r => g r (back c) q

def Local (g : Graph Q I A H) : Prop :=
  ∀ ⦃q a r b s⦄, g q a r → g q b s → (a = b ∧ r = s) ∨ Split a b

/-- The two local rules are syntactic and apply also at unreachable controls. -/
structure Block (Q I A H : Type) where
  edge : Graph Q I A H
  start : Q
  stop : Q
  first : ∀ ⦃q c⦄, ¬edge q c start
  last : ∀ ⦃c q⦄, ¬edge stop c q
  branch : Local edge
  merge : Local (Rev edge)

inductive Run (g : Graph Q I A H) :
    ℕ → Q → Mem I A H → Q → Mem I A H → Prop
  | nil {q x} : Run g 0 q x q x
  | cons {q c r x y n s z} (e : g q c r) (a : Acts c x y)
      (p : Run g n r y s z) : Run g (n+1) q x s z

variable {g : Graph Q I A H} {x y z : Mem I A H} {p q r : Q} {n m : ℕ}

theorem Run.single {a} (e : g p a q) (h : Acts a x y) : Run g 1 p x q y :=
  .cons e h .nil

theorem Run.append (a : Run g n p x q y) (b : Run g m q y r z) :
    Run g (m+n) p x r z := by
  induction a with
  | nil => exact b
  | cons e h _ ih => exact .cons e h (ih b)

theorem Run.rev (a : Run g n p x q y) : Run (Rev g) n q y p x := by
  induction a with
  | nil => exact .nil
  | @cons q c r x y n s z e h _ ih =>
    rw [Nat.add_comm]
    exact ih.append (.single (a := back c) (by simpa [Rev]) (acts_back.mpr h))

theorem Run.unique_end (hl : Local g) (ht : ∀ ⦃c q⦄, ¬g r c q)
    (a : Run g n p x r y) (b : Run g m p x r z) : n = m ∧ y = z := by
  induction a generalizing m with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ _ => exact (ht e).elim
  | cons e h _ ih =>
    cases b with
    | nil => exact (ht e).elim
    | cons f k t =>
      rcases hl e f with ⟨rfl,rfl⟩ | hn
      · obtain rfl := h.det k
        obtain ⟨rfl,rfl⟩ := ih ht t
        exact ⟨rfl,rfl⟩
      · exact (hn.excludes h k).elim

namespace Block

def Executes (b : Block Q I A H) (n : ℕ) (x y : Mem I A H) :=
  Run b.edge n b.start x b.stop y

def reverse (b : Block Q I A H) : Block Q I A H where
  edge := Rev b.edge
  start := b.stop
  stop := b.start
  first _ _ h := b.last h
  last _ _ h := b.first h
  branch := b.merge
  merge := by simpa [Rev, Local] using b.branch

theorem Executes.reverse {b : Block Q I A H} (a : b.Executes n x y) :
    b.reverse.Executes n y x := Run.rev a

inductive Chain (g : Graph Q I A H) (f : Graph R I A H) (s : Q) (t : R) :
    Graph (Q ⊕ R) I A H
  | left {p a q} : g p a q → Chain g f s t (.inl p) a (.inl q)
  | right {p a q} : f p a q → Chain g f s t (.inr p) a (.inr q)
  | bridge : Chain g f s t (.inl s) idle (.inr t)

variable (b : Block Q I A H) (d : Block R I A H)

omit [DecidableEq I] in
private theorem chain_local : Local (Chain b.edge d.edge b.stop d.start) := by
  intro q a r c s u v
  cases u <;> cases v
  · simp only [Sum.inl.injEq]
    apply b.branch <;> assumption
  · exact (b.last ‹_›).elim
  · simp only [Sum.inr.injEq]
    apply d.branch <;> assumption
  · exact (b.last ‹_›).elim
  · exact .inl ⟨rfl,rfl⟩

omit [DecidableEq I] in
theorem incoming {u v w : Q} {a c : Cmd I A H} (e : b.edge v a u) (f : b.edge w c u) :
    (back a = back c ∧ v = w) ∨ Split (back a) (back c) :=
  b.merge (by simpa [Rev] using e) (by simpa [Rev] using f)

omit [DecidableEq I] in
private theorem chain_merge : Local (Rev (Chain b.edge d.edge b.stop d.start)) := by
  intro q a r c s u v
  unfold Rev at u v
  generalize ha : back a = a' at u
  generalize hc : back c = c' at v
  have ea := congrArg back ha
  have ec := congrArg back hc
  simp only [back_back] at ea ec
  clear ha hc
  subst a; subst c
  cases u <;> cases v
  · simp only [Sum.inl.injEq]
    apply b.incoming <;> assumption
  · simp only [Sum.inr.injEq]
    apply d.incoming <;> assumption
  · exact (d.first ‹_›).elim
  · exact (d.first ‹_›).elim
  · exact .inl ⟨rfl,rfl⟩

def seq : Block (Q ⊕ R) I A H where
  edge := Chain b.edge d.edge b.stop d.start
  start := .inl b.start
  stop := .inr d.stop
  first := by intro p a h; cases h; exact b.first ‹_›
  last := by intro a p h; cases h; exact d.last ‹_›
  branch := chain_local b d
  merge := chain_merge b d

variable {b d}

theorem Executes.seq (a : b.Executes n x y) (h : d.Executes m y z) :
    (b.seq d).Executes (m+1+n) x z := by
  have l : ∀ {u v : Q} {x y : Mem I A H} {k}, Run b.edge k u x v y →
      Run (b.seq d).edge k (.inl u) x (.inl v) y := by
    intro u v x y k s
    induction s with
    | nil => exact .nil
    | cons e c _ ih => exact .cons (.left e) c ih
  have r : ∀ {u v : R} {x y : Mem I A H} {k}, Run d.edge k u x v y →
      Run (b.seq d).edge k (.inr u) x (.inr v) y := by
    intro u v x y k s
    induction s with
    | nil => exact .nil
    | cons e c _ ih => exact .cons (.right e) c ih
  exact (l a).append (.cons .bridge rfl (r h))

/-- A successful execution has to reach the first exit. -/
theorem Executes.first (a : (b.seq d).Executes n x z) :
    ∃ m y, b.Executes m x y := by
  suffices ∀ {u : Q} {k} {w : Mem I A H},
      Run (b.seq d).edge k (.inl u) w (.inr d.stop) z →
      ∃ m y, Run b.edge m u w b.stop y from this a
  intro u k
  induction k generalizing u with
  | zero => intro w h; cases h
  | succ k ih =>
    intro w h
    cases h with
    | cons e c s =>
      cases e with
      | bridge => exact ⟨_,_,.nil⟩
      | left f =>
        obtain ⟨m,y,hy⟩ := ih s
        exact ⟨_,_,.cons f c hy⟩

end Block
end Stability.Logical
