import Stability.AppendixA.PortTape

/-!
# Compiling bounded instructions to a binary tape

A finite decision tree describes one instruction. Every node is a possible
starting state. All branches of a tree end in a halt or a jump, so an
immortal run must pass through infinitely many instruction boundaries.
-/

namespace Stability.Binary

open PortWalk PortWalk.Tape

abbrev Bits := ℤ → Bool

inductive Code (Q : Type)
  | halt
  | jump (q : Q)
  | bit (d : Fin 3) (write : Bool → Bool) (lo hi : Code Q)

variable {Q : Type}

def edit (x : Bits) (d : Fin 3) (a : Bool) : Bits :=
  fun k => if k + delta d = 0 then a else x (k + delta d)

open Code

def exec : Code Q → Bits → Option (Config Q)
  | halt, _ => none
  | jump q, x => some (q,x)
  | bit d w lo hi, x =>
    if x 0 then exec hi (edit x d (w true)) else exec lo (edit x d (w false))

def nodes : Code Q → Set (Code Q)
  | halt => {halt}
  | jump q => {jump q}
  | bit d w l h => insert (bit d w l h) (nodes l ∪ nodes h)

theorem root (c : Code Q) : c ∈ nodes c := by cases c <;> simp [nodes]

theorem nodes_finite (c : Code Q) : (nodes c).Finite := by
  induction c with
  | halt | jump => simp [nodes]
  | bit _ _ _ _ a b => exact (a.union b).insert _

theorem below {u c : Code Q} (h : u ∈ nodes c) : nodes u ⊆ nodes c := by
  induction c with
  | halt => simp [nodes] at h; subst u; exact Set.Subset.rfl
  | jump => simp [nodes] at h; subst u; exact Set.Subset.rfl
  | bit d w l r il ir =>
    rw [nodes] at h ⊢
    rcases h with rfl | (hl | hr)
    · rw [nodes]
    · exact (il hl).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    · exact (ir hr).trans (Set.subset_union_right.trans (Set.subset_insert _ _))

abbrev Program (Q : Type) := Q → Code Q

variable (P : Program Q)

def run (v : Config Q) := exec (P v.1) v.2

def states := Set.range (@jump Q) ∪ ⋃ q, nodes (P q)
abbrev State := ↥(states P)

theorem finite [Fintype Q] : (states P).Finite :=
  (Set.finite_range _).union (Set.finite_iUnion fun _ => nodes_finite _)

def boundary (q : Q) : State P := ⟨jump q,.inl ⟨q,rfl⟩⟩

theorem descend {c u : Code Q} (h : c ∈ states P) (hu : u ∈ nodes c) :
    u ∈ states P := by
  rcases h with ⟨q,rfl⟩ | he
  · simp only [nodes,Set.mem_singleton_iff] at hu
    exact .inl ⟨_,hu.symm⟩
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp he
  exact .inr (Set.mem_iUnion.mpr ⟨q,below hq hu⟩)

def dispatch (a : Key (State P)) : State P :=
  match a with
  | (⟨halt,h⟩,_) => ⟨halt,h⟩
  | (⟨jump q,_⟩,_) => ⟨P q, .inr (Set.mem_iUnion.mpr ⟨q,root _⟩)⟩
  | (⟨bit _ _ l r,h⟩,false) =>
    ⟨l,descend P h (by rw [nodes]; exact .inr (.inl (root _)))⟩
  | (⟨bit _ _ l r,h⟩,true) =>
    ⟨r,descend P h (by rw [nodes]; exact .inr (.inr (root _)))⟩

def machine : Machine (State P) where
  enabled a := match a.1.val with
    | halt => false
    | _ => true
  target := dispatch P
  write a := match a.1.val with
    | bit _ w _ _ => w a.2
    | _ => a.2
  move a := match a.1.val with
    | bit d _ _ _ => d
    | _ => 1

theorem start (q : Q) (x : Bits) :
    (machine P).run (boundary P q,x) =
      some (⟨P q,.inr (Set.mem_iUnion.mpr ⟨q,root _⟩)⟩,x) := by
  apply (Machine.run_iff _ _ _).mpr
  refine ⟨rfl,Prod.ext rfl (funext fun k => ?_)⟩
  change edit x 1 (x 0) k = x k
  simp [edit,delta]
  rintro rfl; rfl

theorem left {d w l r h x} (hx : x 0 = false) :
    (machine P).run (⟨bit d w l r,h⟩,x) =
    some (⟨l,descend P h (by rw [nodes]; exact .inr (.inl (root _)))⟩,edit x d (w false)) := by
  apply (Machine.run_iff _ _ _).mpr
  refine ⟨rfl,?_⟩
  unfold Machine.applyRule key
  simp only [hx]
  rfl

theorem right {d w l r h x} (hx : x 0 = true) :
    (machine P).run (⟨bit d w l r,h⟩,x) =
    some (⟨r,descend P h (by rw [nodes]; exact .inr (.inr (root _)))⟩,edit x d (w true)) := by
  apply (Machine.run_iff _ _ _).mpr
  refine ⟨rfl,?_⟩
  unfold Machine.applyRule key
  simp only [hx]
  rfl

theorem finish {c : Code Q} {h : c ∈ states P} {x : Bits}
    (hi : Infinite (machine P).run (⟨c,h⟩,x)) :
    ∃ v, exec c x = some v ∧ Infinite (machine P).run (boundary P v.1,v.2) := by
  induction c generalizing x with
  | halt =>
    obtain ⟨_,e,_⟩ := hi.next
    change none = some _ at e
    contradiction
  | jump q => exact ⟨_,rfl,hi⟩
  | bit d w l r il ir =>
    cases hx : x 0
    · simpa only [exec,hx,Bool.false_eq_true,ite_false] using
        il ((infinite_iff (left P hx)).mp hi)
    · simpa only [exec,hx,ite_true] using ir ((infinite_iff (right P hx)).mp hi)

theorem immortal : (∃ a, Infinite (machine P).run a) ↔ ∃ v, Infinite (run P) v := by
  constructor
  · rintro ⟨⟨⟨c,h⟩,x⟩,ha⟩
    obtain ⟨v,_,hv⟩ := finish P ha
    refine ⟨v,infinite_of_invariant
      (P := fun u => Infinite (machine P).run (boundary P u.1,u.2)) ?_ hv⟩
    intro u hu
    exact finish P ((infinite_iff (start P u.1 u.2)).mp hu)
  · rintro ⟨⟨q,x⟩,hi⟩
    refine ⟨(boundary P q,x),infinite_of_invariant
      (P := fun a => ∃ v, exec a.1.val a.2 = some v ∧ Infinite (run P) v) ?_ ⟨_,rfl,hi⟩⟩
    rintro ⟨⟨c,h⟩,y⟩ ⟨v,he,hv⟩
    change exec c y = some v at he
    cases c with
    | halt => contradiction
    | jump q =>
      cases he
      obtain ⟨w,hw,hw'⟩ := hv.next
      exact ⟨_,start P q y,w,hw,hw'⟩
    | bit d w l r =>
      cases hy : y 0
      · exact ⟨_,left P hy,v,by simpa [exec,hy] using he,hv⟩
      · exact ⟨_,right P hy,v,by simpa [exec,hy] using he,hv⟩

end Stability.Binary
