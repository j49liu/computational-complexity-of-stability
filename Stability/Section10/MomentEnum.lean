import Mathlib

/-! # A uniform list of moment coordinates for Theorem 10.1

Both the alphabet size and the degree bound are inputs. Generate each
nonempty word up to the specified length once, then retain the sorted
words as canonical representatives of multisets. -/

namespace Stability.Moments.Polynomial.Raw

private theorem insert_pr : Primrec₂ (List.orderedInsert (α := ℕ) (· ≤ ·)) := by
  let step (z : ℕ × List ℕ) (p : ℕ × List ℕ × List ℕ) :=
    if z.1 ≤ p.1 then z.1 :: p.1 :: p.2.1 else p.1 :: p.2.2
  have hs : Primrec₂ step :=
    (Primrec.ite (Primrec.nat_le.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.list_cons.comp (Primrec.fst.comp .fst)
        (Primrec.list_cons.comp (Primrec.fst.comp .snd)
          (Primrec.fst.comp (Primrec.snd.comp .snd))))
      (Primrec.list_cons.comp (Primrec.fst.comp .snd)
        (Primrec.snd.comp (Primrec.snd.comp .snd)))).to₂
  apply (Primrec.list_rec (h := step) .snd
    (Primrec.list_cons.comp .fst (.const [])) hs).to₂.of_eq
  intro i w
  change List.recOn w [i] (fun a l r => if i ≤ a then i :: a :: l else a :: r) =
    List.orderedInsert (· ≤ ·) i w
  induction w with
  | nil => rfl
  | cons j l ih => rw [List.orderedInsert_cons,← ih]

theorem sort_pr : Primrec (fun w : List ℕ => w.mergeSort) := by
  have h : Primrec (List.insertionSort (α := ℕ) (· ≤ ·)) :=
    Primrec.list_foldr (h := fun (_ : List ℕ) p => List.orderedInsert (· ≤ ·) p.1 p.2)
      .id (.const []) (insert_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact h.of_eq (fun w => (List.mergeSort_eq_insertionSort (· ≤ ·) w).symm)

private def grow (n : ℕ) (l : List (List ℕ)) :=
  (List.range n).flatMap fun i => ([] :: l).map (i :: ·)

private def words (n D : ℕ) := (grow n)^[D] []

def table (n D : ℕ) : List (List ℕ) :=
  (words n D).filter fun w => decide (w.mergeSort = w)

private theorem grow_pr : Primrec₂ grow :=
  (Primrec.list_flatMap (g := fun z i => ([] :: z.2).map (i :: ·))
    (Primrec.list_range.comp .fst)
    (Primrec.list_map (g := fun z w => z.2 :: w)
      (Primrec.list_cons.comp (.const []) (Primrec.snd.comp .fst))
      (Primrec.list_cons.comp (Primrec.snd.comp .fst) .snd).to₂).to₂).to₂

private theorem words_pr : Primrec₂ words :=
  (Primrec.nat_iterate (h := fun z => grow z.1) .snd (.const [])
    (grow_pr.comp (Primrec.fst.comp .fst) .snd).to₂).to₂

theorem table_pr : Primrec₂ table := by
  let add (p : List ℕ × List (List ℕ)) :=
    if p.1.mergeSort = p.1 then p.1 :: p.2 else p.2
  have h : Primrec add :=
    Primrec.ite (Primrec.eq.comp (sort_pr.comp .fst) .fst)
      (Primrec.list_cons.comp .fst .snd) .snd
  have hf : Primrec (fun l : List (List ℕ) => l.filter fun w => decide (w.mergeSort = w)) := by
    apply (Primrec.list_foldr (h := fun _ => add) .id (.const [])
      (h.comp .snd).to₂).of_eq
    intro l
    induction l with
    | nil => rfl
    | cons w l ih =>
      simp only [id_eq] at ih ⊢
      rw [List.foldr_cons,ih,List.filter_cons]
      simp only [add,decide_eq_true_eq]
  exact (hf.comp (words_pr.comp .fst .snd)).to₂

private theorem words_succ (n D : ℕ) : words n (D+1) = grow n (words n D) :=
  Function.iterate_succ_apply' _ _ _

private theorem mem_words {n D : ℕ} {w : List ℕ} :
    w ∈ words n D ↔ w ≠ [] ∧ w.length ≤ D ∧ ∀ i ∈ w, i < n := by
  induction D generalizing w with
  | zero => cases w <;> simp [words]
  | succ D ih =>
    rw [words_succ,grow]
    cases w with
    | nil => simp
    | cons i w =>
      simp only [List.mem_flatMap,List.mem_range,List.mem_map,List.cons.injEq,List.mem_cons,ih,
        List.length_cons,Nat.succ_le_succ_iff]
      by_cases hw : w = [] <;> simp [hw]
      tauto

theorem mem_table {n D : ℕ} {w : List ℕ} :
    w ∈ table n D ↔ w ≠ [] ∧ w.length ≤ D ∧ (∀ i ∈ w, i < n) ∧ w.Pairwise (· ≤ ·) := by
  rw [table,List.mem_filter,mem_words,decide_eq_true_eq]
  have he : w.mergeSort = w ↔ w.Pairwise (· ≤ ·) := by
    refine ⟨fun h => ?_,List.mergeSort_eq_self _⟩
    exact h ▸ List.pairwise_mergeSort' (· ≤ ·) w
  rw [he]
  tauto

private theorem words_nodup (n D : ℕ) : (words n D).Nodup := by
  induction D with
  | zero => exact List.nodup_nil
  | succ D ih =>
    rw [words_succ,grow,List.nodup_flatMap]
    constructor
    · intro i _
      exact (List.nodup_cons.mpr ⟨by simp [mem_words],ih⟩).map List.cons_injective
    apply List.Pairwise.imp _ (show (List.range n).Pairwise (· ≠ ·) from List.nodup_range)
    intro i j hij
    apply List.disjoint_left.mpr
    intro w hi hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,_,he⟩ := List.mem_map.mp hj
    exact hij (List.cons.inj he).1.symm

theorem table_nodup (n D : ℕ) : (table n D).Nodup :=
  (words_nodup n D).filter _

end Stability.Moments.Polynomial.Raw
