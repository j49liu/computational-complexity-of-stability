import Stability.AppendixA.Words
import Stability.AppendixA.CounterPrimitive

/-! # Finite control graphs for unary register computations

Each natural number is stored on one stack above its bottom marker.
A counted loop pops one letter for every iteration, then pops and
restores the marker. The graph has a single entrance and exit. -/
namespace Stability.Logical.Algorithm

open Cmd Counter
variable {I A Q R : Type}

def skip (I A : Type) : Algorithm Unit I A where
  edge _ _ _ := False
  start := ()
  stop := ()
  first := by simp
  last := by simp
  branch := by simp [Local]

def single (c : Cmd I A Empty) : Algorithm Bool I A where
  edge p a q := p = false ∧ a = c ∧ q = true
  start := false
  stop := true
  first := by simp
  last := by simp
  branch := by rintro _ _ _ _ _ ⟨-,rfl,rfl⟩ ⟨-,rfl,rfl⟩; exact .inl ⟨rfl,rfl⟩

variable (a : Algorithm Q I A) (b : Algorithm R I A)

def seq : Algorithm (Q ⊕ R) I A where
  edge := Block.Chain a.edge b.edge a.stop b.start
  start := .inl a.start
  stop := .inr b.stop
  first := by intro p c h; cases h; exact a.first ‹_›
  last := by intro c p h; cases h; exact b.last ‹_›
  branch := by
    intro q x r y s u v
    cases u <;> cases v
    · simp only [Sum.inl.injEq]; apply a.branch <;> assumption
    · exact (a.last ‹_›).elim
    · simp only [Sum.inr.injEq]; apply b.branch <;> assumption
    · exact (a.last ‹_›).elim
    · exact .inl ⟨rfl,rfl⟩

variable [DecidableEq I]
variable {a b}

def Runs (a : Algorithm Q I A) (t : ℕ) (x y : Mem I A Empty) :=
  Run a.edge t a.start x a.stop y

theorem Runs.single {c : Cmd I A Empty} {x y : Mem I A Empty} (h : Acts c x y) :
    (Algorithm.single c).Runs 1 x y := Run.single ⟨rfl,rfl,rfl⟩ h

theorem Runs.seq {n m x y z} (u : a.Runs n x y) (v : b.Runs m y z) :
    (a.seq b).Runs (m+1+n) x z := by
  have l : ∀ {p q : Q} {x y : Mem I A Empty} {k}, Run a.edge k p x q y →
      Run (a.seq b).edge k (.inl p) x (.inl q) y := by
    intro p q x y k h
    induction h with
    | nil => exact .nil
    | cons e c _ ih => exact .cons (.left e) c ih
  have r : ∀ {p q : R} {x y : Mem I A Empty} {k}, Run b.edge k p x q y →
      Run (a.seq b).edge k (.inr p) x (.inr q) y := by
    intro p q x y k h
    induction h with
    | nil => exact .nil
    | cons e c _ ih => exact .cons (.right e) c ih
  exact (l u).append (.cons .bridge rfl (r v))

theorem Runs.unseq {n x z} (u : (a.seq b).Runs n x z) :
    ∃ m k y, a.Runs m x y ∧ b.Runs k y z := by
  have r : ∀ {n} {q : R} {y}, Run (a.seq b).edge n (.inr q) y (.inr b.stop) z →
      Run b.edge n q y b.stop z := by
    intro n
    induction n with
    | zero => intro q y h; cases h; exact .nil
    | succ n ih =>
      intro q y h
      cases h with
      | cons e c s =>
        cases e with
        | right f => exact .cons f c (ih s)
  suffices ∀ {n} {q : Q} {x}, Run (a.seq b).edge n (.inl q) x (.inr b.stop) z →
      ∃ m k y, Run a.edge m q x a.stop y ∧ b.Runs k y z from this u
  intro n
  induction n with
  | zero => intro q x h; cases h
  | succ n ih =>
    intro q x h
    cases h with
    | cons e c s =>
      cases e with
      | left f =>
        obtain ⟨m,k,y,p,w⟩ := ih s
        exact ⟨_,_,_,.cons f c p,w⟩
      | bridge =>
        simp only [Acts] at c
        subst_vars
        exact ⟨_,_,_,.nil,r s⟩

theorem Runs.acts {n x z} {c : Cmd I A Empty} (u : (Algorithm.single c).Runs n x z) : Acts c x z := by
  unfold Runs at u
  change Run (Algorithm.single c).edge n false x true z at u
  cases u with
  | cons e h r =>
    obtain ⟨_,rfl,rfl⟩ := e
    cases r with
    | nil => exact h
    | cons e' => cases e'.1

inductive LoopState (Q : Type)
  | start | test | body (q : Q) | bottom | stop
  deriving Fintype

open LoopState

inductive LoopEdge (i : I) (b : Algorithm Q I (Option Unit)) :
    Graph (LoopState Q) I (Option Unit) Empty
  | enter : LoopEdge i b .start idle test
  | more : LoopEdge i b test (pop i (some ())) (body b.start)
  | step {x y z} : b.edge x y z → LoopEdge i b (body x) y (body z)
  | back : LoopEdge i b (body b.stop) idle test
  | done : LoopEdge i b test (pop i none) bottom
  | restore : LoopEdge i b bottom (push i none) .stop

def loop (i : I) (b : Algorithm Q I (Option Unit)) : Algorithm (LoopState Q) I (Option Unit) where
  edge := LoopEdge i b
  start := .start
  stop := .stop
  first := by intro p c h; cases h
  last := by intro c p h; cases h
  branch := by
    intro q x r y s u v
    cases u <;> cases v <;> try exact .inl ⟨rfl,rfl⟩
    · exact .inr (.data i (by decide))
    · simp only [LoopState.body.injEq]; apply b.branch <;> assumption
    · exact (b.last ‹_›).elim
    · exact (b.last ‹_›).elim
    · exact .inr (.data i (by decide))

end Stability.Logical.Algorithm

namespace Stability.Unary
open Logical Counter

abbrev Algo (Q : Type) (m : ℕ) := Algorithm Q (Fin m) (Option Unit)
abbrev Store (m : ℕ) := Mem (Fin m) (Option Unit) Empty
def unary (n : ℕ) := List.replicate n ()
def store (m : ℕ) (s : Bank) : Store m := (fun i => word (unary (s i.val)),[])

variable {m i : ℕ}

theorem push_eq (s : Bank) (hi : i < m) :
    store m (bump i s) = (put (store m s).1 ⟨i,hi⟩ (some ()),[]) := by
  refine Prod.ext (funext fun j => ?_) rfl
  dsimp only
  by_cases h : j = ⟨i,hi⟩
  · subst j
    rw [put_at]
    simp [store,bump_same,word,unary,List.replicate_succ]
  rw [put_away _ h]
  exact congrArg (fun n => word (unary n)) (bump_other (fun e => h (Fin.ext e)) s)

theorem pop_eq (s : Bank) (hi : i < m) (h : 0 < s i) :
    store m s = (put (store m (down i s)).1 ⟨i,hi⟩ (some ()),[]) := by
  rw [← push_eq,show bump i (down i s) = s by
    funext j
    by_cases hj : j = i
    · subst j; rw [bump_same,down_same]; omega
    rw [bump_other hj,down_other hj]]

end Stability.Unary

namespace Stability.Unary
open Logical Counter Algorithm
variable {Q : Type} {m i : ℕ} {s t u : Bank} {b : Algo Q m} {n k : ℕ}

def Through (b : Algo Q m) (i : Fin m) (n : ℕ) (s t : Bank) :=
  Run (LoopEdge i b) n .test (store m s) .stop (store m t)

theorem Through.finish (b : Algo Q m) (hi : i < m) (hz : s i = 0) :
    Through b ⟨i,hi⟩ 2 s s := by
  let x : Store m := (Function.update (store m s).1 ⟨i,hi⟩ [],[])
  have h : store m s = (put x.1 ⟨i,hi⟩ none,[]) := by
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases hj : j = ⟨i,hi⟩
    · subst j; simp [x,store,hz,word,unary]
    simp [x,hj]
  exact .cons .done (y := x) h (.cons .restore h .nil)

theorem Through.more {hi : i < m} (h : 0 < s i)
    (a : b.Runs n (store m (down i s)) (store m t)) (c : Through b ⟨i,hi⟩ k t u) :
    Through b ⟨i,hi⟩ (k+1+n+1) s u := by
  have l : ∀ {p q : Q} {x y : Store m} {r}, Run b.edge r p x q y →
      Run (LoopEdge ⟨i,hi⟩ b) r (.body p) x (.body q) y := by
    intro p q x y r h
    induction h with
    | nil => exact .nil
    | cons e c _ ih => exact .cons (.step e) c ih
  exact .cons .more (y := store m (down i s)) (pop_eq _ hi h) ((l a).append (.cons .back rfl c))

theorem Through.enter {hi : i < m} (a : Through b ⟨i,hi⟩ n s t) :
    (loop ⟨i,hi⟩ b).Runs (n+1) (store m s) (store m t) :=
  .cons .enter rfl a

end Stability.Unary
