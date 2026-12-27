import Stability.AppendixA.CounterApply

/-! # Inverting the numerical packed update by bounded search

At most eight windows, L states, and L+1 port names are needed, where
L is the length of the printed table. The direction is computed from
these data, so there is no search over signed integers.
-/
namespace Stability.Counter.Print.Ordered
open PortWalk PortWalk.Tape

def cellsList : List Cells :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].map fun c => ![a,b,c]

theorem cells_all (w : Cells) : w ∈ cellsList := by
  apply List.mem_flatMap.mpr
  refine ⟨w 0,by cases w 0 <;> simp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w 1,by cases w 1 <;> simp,?_⟩
  apply List.mem_map.mpr
  refine ⟨w 2,by cases w 2 <;> simp,?_⟩
  funext i
  fin_cases i <;> rfl

def candidate (l : Table) (w : Header) (a : ℕ) : Data :=
  (w,direction l w a,a)

def cohort (l : Table) (q : ℕ) : List Data :=
  cellsList.flatMap fun b => (List.range (l.length+1)).map (candidate l (q,b))

def candidates (l : Table) :=
  (List.range l.length).flatMap (cohort l)

theorem length_flat {A B : Type} (f : A → List B) (n : ℕ) (h : ∀ a, (f a).length = n)
    (l : List A) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]
    ring

theorem candidates_length (l : Table) :
    (candidates l).length = 8*l.length*(l.length+1) := by
  have hs (q : ℕ) : (cohort l q).length = 8*(l.length+1) := by
    rw [cohort,length_flat _ (l.length+1) (fun b => by simp)]
    rfl
  rw [candidates,length_flat _ _ hs,List.length_range]
  ring

theorem candidate_mem (l : Table) (w : Header) (a : ℕ)
    (hw : w.1 < l.length) (ha : a ≤ l.length) :
    candidate l w a ∈ candidates l := by
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr hw,List.mem_flatMap.mpr
    ⟨_,cells_all w.2,List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_iff.mpr ha),rfl⟩⟩⟩

variable {N : ℕ} (M : Machine (Fin N))

theorem name_le (l : Option (Rule N)) : name l ≤ (matrix M).length := by
  cases l with
  | none => exact Nat.zero_le _
  | some r =>
    rw [name,← key_number,matrix_eq_keys,List.length_map]
    exact List.idxOf_lt_length_of_mem (all_keys _)

theorem candidates_complete {x y : Data} (h : forward (matrix M) x = some y) :
    x ∈ candidates (matrix M) := by
  obtain ⟨w,i,_,rfl⟩ := forward_valid M h
  have ht : (headCode w).1 < (matrix M).length := by
    rw [matrix_length]
    change w.1.val < _
    omega
  have he := candidate_mem _ _ _ ht (name_le M (label M w i))
  simpa only [candidate,direction_eq,code,entry] using he

def inverse (l : Table) (y : Data) :=
  ((candidates l).filter fun x => decide (forward l x = some y)).head?

theorem inverse_sound {l : Table} {y x : Data} (h : inverse l y = some x) :
    forward l x = some y :=
  of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_head? h)).2

theorem inverse_iff (x y : Data) :
    inverse (matrix M) y = some x ↔ forward (matrix M) x = some y := by
  refine ⟨inverse_sound,fun h => ?_⟩
  cases e : inverse (matrix M) y with
  | none =>
    have he := List.filter_eq_nil_iff.mp (List.head?_eq_none_iff.mp e)
    exact (he x (candidates_complete M h) (decide_eq_true h)).elim
  | some z => rw [forward_injective _ (inverse_sound e) h]

theorem inverse_step {x y : Cfg N} {i j : ℕ} (h : (ports M).step (x,i) = some (y,j)) :
    inverse (matrix M) (code (output M y j)) = some (code (entry M (view x) i)) :=
  (inverse_iff M _ _).mpr (forward_step _ h)

end Stability.Counter.Print.Ordered
