import Stability.AppendixA.TransferDecodeLength

/-! # Preservation of the finite rectangular frame

The spare cell cannot be overwritten. If an operation started in a
properly framed configuration finishes at all, the framing, the
capacity and both exterior streams are unchanged. -/
namespace Stability.Transfer
open Stream' (cons)
variable {I A : Type}

private theorem uncons {a b : Letter I A} {r s : Word I A}
    (h : cons a r = cons b s) : a = b ∧ r = s :=
  ⟨congrFun h 0,funext fun k => congrFun h (k+1)⟩

theorem front_injective {xs ys : List (Col I A)} {r s : Word I A}
    (hl : xs.length = ys.length) (he : front xs r = front ys s) :
    xs = ys ∧ r = s := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp hl.symm
    exact ⟨rfl,he⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      obtain ⟨e,h⟩ := uncons he
      obtain rfl := Letter.col.inj e
      obtain ⟨rfl,rfl⟩ := ih (Nat.succ.inj hl) h
      exact ⟨rfl,rfl⟩

theorem front_stop (xs : List (Col I A)) (r : Word I A) :
    front xs r xs.length = r 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

variable [DecidableEq I] {i : I} {a : A} {x y z : Tape I A}

theorem Writes.det (h : Writes i a x y) (g : Writes i a x z) : y = z := by
  obtain ⟨xs,c,d,l,r,hx,_,_,_,he,rfl⟩ := h.window
  obtain ⟨ys,e,f,u,v,hy,_,_,_,hf,rfl⟩ := g.window
  obtain ⟨rfl,hh⟩ := Prod.mk.inj (he.symm.trans hf)
  obtain ⟨rfl,h₁⟩ := front_injective (hx.trans hy.symm) (uncons hh).2
  obtain ⟨h₂,h₃⟩ := uncons h₁
  obtain rfl := Letter.col.inj h₂
  rw [h₃]

theorem Writes.inj (h : Writes i a y x) (g : Writes i a z x) : y = z := by
  have hlen := Nat.succ.inj (h.length.symm.trans g.length)
  obtain ⟨xs,c,d,l,r,hx,_,hc,_,rfl,he⟩ := h.window
  obtain ⟨ys,e,f,u,v,hy,_,hd,_,rfl,hf⟩ := g.window
  obtain ⟨rfl,hh⟩ := Prod.mk.inj (he.symm.trans hf)
  obtain ⟨rfl,h₁⟩ := front_injective (hx.trans (hlen.trans hy.symm)) (uncons hh).2
  obtain ⟨h₂,h₃⟩ := uncons h₁
  obtain rfl := (insert_inj hc hd (Letter.col.inj h₂)).2
  rw [h₃]

theorem Physical.det {c : Op I A} (h : Physical c x y) (g : Physical c x z) :
    y = z := by
  cases c with
  | idle => exact (show y = x from h).trans (show z = x from g).symm
  | use p _ _ =>
    cases p
    · exact Writes.inj h g
    · exact Writes.det h g

variable {s : I → List A} {n : ℕ} {l r : Word I A}

/-- The spare cell check uses a column, which cannot coincide with
the right delimiter of the frame. -/
theorem Writes.spare (h : Writes i a (frame (columns s n) l r) y)
    (hn : ∀ j, (s j).length < n) : (s i).length + 1 < n := by
  obtain ⟨xs,c,d,u,v,hx,_,_,_,he,_⟩ := h.window
  rw [contents_frame s hn] at hx
  by_contra! h'
  have hk : (xs ++ [c]).length = (columns s n).length := by
    simp only [List.length_append,List.length_singleton,length_columns,hx]
    exact le_antisymm (hn i) h'
  have hh : front (xs ++ [c]) (cons (.col d) v) = front (columns s n) (cons .right r) := by
    rw [front_append,front,front]
    exact (uncons (Prod.mk.inj he.symm).2).2
  have h₀ := (front_injective hk hh).2
  cases (uncons h₀).1

omit [DecidableEq I] in
private theorem split_columns (s : I → List A) (k b : ℕ) :
    columns s (k+1+1+b) = columns s k ++ row s k :: row s (k+1) ::
      (List.range b).map (fun j => row s (k+1+1+j)) := by
  unfold columns
  rw [List.range_add,List.range_succ,List.range_succ]
  simp [Function.comp_def]

theorem writes_frame (s : I → List A) (i : I) (a : A)
    (hn : (s i).length + 1 < n) (l r : Word I A) :
    Writes i a (frame (columns s n) l r) (frame (columns (Logical.put s i a) n) l r) := by
  let k := (s i).length
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show k+1+1 ≤ n from hn)
  have hx : columns (Logical.put s i a) k = columns s k :=
    List.map_congr_left fun _ hj => row_away s i a (List.mem_range.mp hj).ne
  have hy : (List.range b).map (fun j => row (Logical.put s i a) (k+1+1+j)) =
      (List.range b).map (fun j => row s (k+1+1+j)) :=
    List.map_congr_left fun j _ => row_away s i a (by unfold k; omega)
  rw [split_columns,split_columns,hx,hy,row_away s i a
    (show k+1 ≠ (s i).length by unfold k; omega),row_put]
  have hxs : ∀ c ∈ columns s k, c i ≠ none := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    simpa [row,k] using List.mem_range.mp hj
  simp only [frame,front_append,front]
  exact ⟨_,_,_,_,_,hxs,show row s k i = none by simp [k,row],
    show row s (k+1) i = none by simp [k,row],rfl,rfl⟩

theorem Physical.preserves {c : Op I A} (h : Physical c (frame (columns s n) l r) y)
    (hn : ∀ j, (s j).length < n) :
    y = frame (columns (contents y) n) l r ∧ ∀ j, (contents y j).length < n := by
  cases c with
  | idle =>
    obtain rfl : y = frame (columns s n) l r := h
    rw [contents_frame s hn]
    exact ⟨rfl,hn⟩
  | use p i a =>
    cases p with
    | true =>
      have hw : Writes i a (frame (columns s n) l r) y := h
      have hs := hw.spare hn
      rw [hw.contents,contents_frame s hn]
      refine ⟨hw.det (writes_frame s i a hs l r),fun j => ?_⟩
      by_cases hj : j = i
      · subst j; simpa using hs
      · rw [Logical.put_away _ hj]; exact hn j
    | false =>
      have hw : Writes i a y (frame (columns s n) l r) := h
      have he := hw.contents
      rw [contents_frame s hn] at he
      have hs : (contents y i).length + 1 < n := by simpa [he] using hn i
      constructor
      · have hd := writes_frame (contents y) i a hs l r
        rw [← he] at hd
        exact hw.inj hd
      intro j
      by_cases hj : j = i
      · subst j; omega
      · simpa [he,hj] using hn j

end Stability.Transfer
