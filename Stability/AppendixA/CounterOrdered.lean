import Stability.AppendixA.CounterPadding

/-! # Ordered predecessor ports for printed machines

The list scans two transitions for each state, in the same order
as the printer. The degree and both directions of the numbering
use this finite list directly.
-/
namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

variable {N : ℕ}
abbrev State (N : ℕ) := Fin N
abbrev Rule (N : ℕ) := Key (Fin N)
abbrev Frame (N : ℕ) := Window (Fin N)
abbrev Cfg (N : ℕ) := Config (Fin N)

def number (r : Rule N) := 2*r.1.val + r.2.toNat

def keys (N : ℕ) : List (Rule N) :=
  (List.finRange N).flatMap (fun q => [(q,false),(q,true)])

theorem all_keys (r : Rule N) : r ∈ keys N := by
  rcases r with ⟨q,b⟩
  cases b <;> simp [keys]

theorem keys_sorted (N : ℕ) : (keys N).Pairwise (fun r s => number r < number s) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    simp [number]
  apply (List.pairwise_lt_finRange N).imp
  intro i j hij r hr s hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [number] <;> omega

theorem key_number (r : Rule N) : (keys N).idxOf r = number r := by
  have he (v : List (Fin N)) (q : Fin N) (b : Bool) :
      (v.flatMap (fun i => [(i,false),(i,true)])).idxOf (q,b) =
        2*v.idxOf q + (if q ∈ v then b.toNat else 0) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      by_cases e : q = i
      · subst i
        cases b <;> simp
      simp [e,Ne.symm e] at ih ⊢
      omega
  rcases r with ⟨q,b⟩
  rw [keys,he]
  simp [number]

variable (M : Machine (Fin N))

theorem matrix_eq_keys :
    matrix M = (keys N).map (fun r => transition M r.1 r.2) := by
  rw [keys,List.map_flatMap]
  rfl

theorem matrix_at (r : Rule N) :
    (matrix M)[number r]? = some (transition M r.1 r.2) := by
  have h := List.idxOf_lt_length_of_mem (all_keys r)
  rw [matrix_eq_keys,← key_number,List.getElem?_map,List.getElem?_eq_getElem h,
    List.getElem_idxOf h]
  rfl

def accepts (w : Frame N) (r : Rule N) : Bool :=
  M.enabled r && (M.target r == w.1) && (M.write r == w.2 (M.move r))

def incoming (w : Frame N) : List (Rule N) := (keys N).filter (accepts M w)

theorem mem_incoming (w : Frame N) (r : Rule N) :
    r ∈ incoming M w ↔ M.Incoming w r := by
  simp [incoming,accepts,all_keys,Machine.Incoming,and_assoc]

theorem sorted (w : Frame N) :
    (incoming M w).Pairwise (fun r s => number r < number s) :=
  (keys_sorted N).filter _

theorem unique (w : Frame N) : (incoming M w).Nodup :=
  (sorted M w).imp fun {r s} h e => by subst s;exact Nat.lt_irrefl _ h

theorem degree_le (w : Frame N) : (incoming M w).length ≤ (matrix M).length := by
  rw [matrix_eq_keys,List.length_map]
  exact List.length_filter_le _ _

def previous (x : Cfg N) (i : ℕ) : Cfg N :=
  if h : i < (incoming M (view x)).length then M.undo (incoming M (view x))[i] x else x

def index (x : Cfg N) : ℕ :=
  (incoming M (view (M.applyRule (key x) x))).idxOf (key x)

theorem index_eq {x y : Cfg N} (h : M.run x = some y) :
    index M x = (incoming M (view y)).idxOf (key x) := by
  rw [index,((M.run_iff _ _).mp h).2]

theorem previous_spec (x : Cfg N) (i : ℕ) (hi : i < (incoming M (view x)).length) :
    M.run (previous M x i) = some x ∧ index M (previous M x i) = i := by
  have hm := (mem_incoming M (view x) _).mp (List.getElem_mem hi)
  rw [previous,dite_eq_left hi]
  have e : M.run (M.undo (incoming M (view x))[i] x) = some x := by
    rw [Machine.run_iff,Machine.key_undo]
    exact ⟨hm.1,M.apply_undo hm⟩
  exact ⟨e,by rw [index_eq _ e,Machine.key_undo,(unique M _).idxOf_getElem]⟩

theorem next_spec (x y : Cfg N) (h : M.run x = some y) :
    index M x < (incoming M (view y)).length ∧ previous M y (index M x) = x := by
  obtain ⟨he,rfl⟩ := (M.run_iff _ _).mp h
  have hm := (mem_incoming M _ _).mpr (M.apply_incoming x he)
  have hi := List.idxOf_lt_length_of_mem hm
  rw [index,previous,dite_eq_left hi,List.getElem_idxOf hi,Machine.undo_apply]
  exact ⟨hi,rfl⟩

def ports : Ports M.run where
  degree x := (incoming M (view x)).length
  child := previous M
  index := index M
  down := previous_spec M
  up := next_spec M

theorem infinite_iff :
    (∃ x, Infinite M.run x) ↔ ∃ p, Infinite (ports M).step p := by
  let : TopologicalSpace (Fin N) := ⊥
  let : DiscreteTopology (Fin N) := ⟨rfl⟩
  exact (ports M).infinite_iff_walk M.closed_graph

theorem twoSided_iff :
    (∃ x, Infinite M.run x) ↔ ∃ p, TwoSided (ports M).step p := by
  let : TopologicalSpace (Fin N) := ⊥
  let : DiscreteTopology (Fin N) := ⟨rfl⟩
  exact (ports M).twoSided_iff_walk M.closed_graph

end Stability.Counter.Print.Ordered
