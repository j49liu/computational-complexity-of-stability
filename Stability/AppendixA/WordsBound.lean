import Stability.AppendixA.Words

/-! # Linear time and space for reversible word operations

Each bank contains one bottom marker per stack. Only the designated
input ports contain letters above those markers. The scratch and
history stacks start empty. -/

namespace Stability.Logical

variable {I A Q R : Type} [DecidableEq I] [Fintype I]

private theorem data_cells (o : List I) (ho : o.Nodup) (x : I → List A) :
    (∑ i, (data o x i).length) = size o x + Fintype.card I := by
  have h (i : I) :
      (data o x i).length = (if i ∈ o.toFinset then (x i).length else 0) + 1 := by
    by_cases hi : i ∈ o <;> simp [data,word,hi]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Fintype.sum_ite_mem,List.sum_toFinset _ ho]
  simp [size]

theorem initial_cells (H : Type) (o : List I) (ho : o.Nodup) (x : I → List A) :
    cells (initial (H := H) o x) = size o x + 2 * Fintype.card I := by
  rw [cells,← (Slot.proxyTypeEquiv I).sum_comp,Fintype.sum_sum_type,
    Fintype.sum_sigma,Fintype.sum_bool,Fintype.sum_unique (ι := Unit)]
  change (∑ _ : I, 1) + (∑ i, (data o x i).length) + 0 + 0 = _
  rw [data_cells o ho]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  omega

variable [Fintype Q] [Fintype R] [Fintype A]
    (f : Algorithm Q I (Option A)) (g : Algorithm R I (Option A))

/-- Lemma A.2, with explicit costs for the two stack algorithms.
The bound on cells applies at every step of every successful computation.
At the exit all work stacks have their original contents. -/
theorem words_bound (o : List I) (ho : o.Nodup) (F : (I → List A) → (I → List A) → Prop)
    (success : ∀ x y, F x y → ∃ n m, f.Computes o x y n ∧ g.Computes o y x m)
    (domain : ∀ x k w, Run f.edge k f.start (data o x,[]) f.stop w → ∃ y, F x y) :
    ∃ (S : Type) (_ : Fintype S)
      (c : Block S (Slot I) (Option A) (LogAlphabet Q R I A)),
      (∀ x, (∃ k z, c.Executes k (initial o x) z) ↔ ∃ y, F x y) ∧
      ∀ x y, F x y → ∃ n m, f.Computes o x y n ∧ g.Computes o y x m ∧
        (∀ k z, c.Executes k (initial o x) z ↔
          k = 4*(n+m) + 5*size o x + 15*size o y + 20*o.length + 7 ∧ z = initial o y) ∧
        (∀ k q z, Run c.edge k c.start (initial o x) q z →
          cells z ≤ 4*(n+m) + 6*size o x + 15*size o y + 20*o.length + 2*Fintype.card I + 7) := by
  obtain ⟨S,hS,c,hc,hs⟩ := words f g o ho F success domain
  refine ⟨S,hS,c,hc,?_⟩
  intro x y hxy
  obtain ⟨n,m,hn,hm,he,hb⟩ := hs x y hxy
  have ht : time o x y n m = 4*(n+m) + 5*size o x + 15*size o y + 20*o.length + 7 := by
    unfold time cost
    omega
  refine ⟨n,m,hn,hm,fun k z => by rw [he,ht],?_⟩
  intro k q z hz
  have h := hb k q z hz
  rw [initial_cells _ o ho,ht] at h
  omega

end Stability.Logical
