import Stability.AppendixA.TransferScan

/-! # Representation of logical stacks by a rectangular window -/
namespace Stability.Transfer

variable {Q I A : Type}

def row (s : I → List A) (k : ℕ) : Col I A := fun i => (s i).reverse[k]?

def columns (s : I → List A) (n : ℕ) : List (Col I A) := (List.range n).map (row s)

@[simp] theorem length_columns (s : I → List A) (n : ℕ) :
    (columns s n).length = n := by simp [columns]

private theorem window (s : I → List A) (k b : ℕ) :
    columns s (k+1+1+b) = columns s k ++ row s k :: row s (k+1) ::
      (List.range b).map (fun j => row s (k+1+1+j)) := by
  unfold columns
  rw [List.range_add,List.range_succ,List.range_succ]
  simp [Function.comp_def]

variable [DecidableEq I]

theorem row_put (s : I → List A) (i : I) (a : A) :
    row (Logical.put s i a) (s i).length = insert (row s (s i).length) i a := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [row,insert]
  simp [row,insert,hj]

theorem row_away (s : I → List A) (i : I) (a : A) {k : ℕ} (hk : k ≠ (s i).length) :
    row (Logical.put s i a) k = row s k := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [row,Logical.put_at,List.reverse_cons]
    rcases lt_or_gt_of_ne hk with h|h
    · exact List.getElem?_append_left (by simpa)
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simpa using h.le)]
  simp [row,hj]

variable {q t : Q} {g : Graph Q I A} {i : I} {a : A} {n : ℕ}

theorem push (h : g q (.use true i a) t) (s : I → List A) (hn : (s i).length+1 < n)
    (l r : Word I A) :
    Run g (2*(s i).length+6) (.base q) (frame (columns s n) l r)
      (.base t) (frame (columns (Logical.put s i a) n) l r) := by
  let k := (s i).length
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k+1+1 ≤ n from hn)
  have hx : columns (Logical.put s i a) k = columns s k :=
    List.map_congr_left fun _ hj => row_away s i a (List.mem_range.mp hj).ne
  have hy : (List.range b).map (fun j => row (Logical.put s i a) (k+1+1+j)) =
      (List.range b).map (fun j => row s (k+1+1+j)) :=
    List.map_congr_left fun j _ => row_away s i a (by unfold k; omega)
  rw [window,window,hx,hy,row_away s i a (show k+1 ≠ (s i).length by unfold k; omega),
    row_put]
  have hxs : ∀ c ∈ columns s k, c i ≠ none := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hj' := List.mem_range.mp hj
    simp [row,k] at hj' ⊢
    exact hj'
  have he : row s k i = none := by simp [row,k]
  have he' : row s (k+1) i = none := by simp [row,k]
  simpa only [length_columns] using push_window h (columns s k) hxs he he'
    ((List.range b).map (fun j => row s (k+1+1+j))) l r

theorem pop (h : g q (.use false i a) t) (s : I → List A) (hn : (s i).length+1 < n)
    (l r : Word I A) :
    Run g (2*(s i).length+6) (.base q) (frame (columns (Logical.put s i a) n) l r)
      (.base t) (frame (columns s n) l r) := by
  simpa only [converse_converse,reflect] using
    (push (show converse g t (.use true i a) q from h) s hn l r).backward

end Stability.Transfer
