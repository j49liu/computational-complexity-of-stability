import Stability.Section11.EndpointTables

/-! # Exact degree of the converted polynomial field

The test uses the sum of all contributions to a coefficient, including
terms from repeated rows. Thus even cancellation across all terms of the
largest input degree is handled by the same equivalence. -/
noncomputable section
namespace Stability.Endpoint.Code
open Plane Pad Power

variable {n : ℕ}

def tableIndex (k : Multi n) : Fin (n+2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (multiVec k)

theorem tableIndex_injective : Function.Injective (tableIndex (n := n)) := by
  have h : Function.LeftInverse exponentCode (multiVec (n := n)) := by
    intro k
    simp [exponentCode,multiVec,vec]
  exact Finsupp.equivFunOnFinite.symm.injective.comp h.injective

theorem tableIndex_surjective : Function.Surjective (tableIndex (n := n)) := by
  intro k
  refine ⟨exponentCode (Finsupp.equivFunOnFinite k),?_⟩
  rw [tableIndex,multiVec_exponentCode,Equiv.symm_apply_apply]

@[simp] theorem tableIndex_degree (k : Multi n) :
    (tableIndex k).sum (fun _ e => e) = degree k := by
  rw [degree_vec,Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem coefficient_ofTable (l : Poly.Table n) (k : Multi n) (i : Fin (n+2)) :
    ((system (ofTable l) i).coeff (tableIndex k) : ℝ) =
      (sep n).symm (Power.read (Poly.coeff l k)) i := by
  induction l with
  | nil => simp [system,ofTable,Poly.coeff]
  | cons a l ih =>
    change (↑((term (multiVec a.1,column a.2 i) +
      system (ofTable l) i).coeff (tableIndex k)) : ℝ) = _
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Rat.cast_add,ih]
    change (↑((MvPolynomial.monomial (tableIndex a.1) (rat (column a.2 i))).coeff
      (tableIndex k)) : ℝ) + _ = (sep n).symm
        (Power.read (if a.1 = k then Poly.plus a.2 (Poly.coeff l k) else Poly.coeff l k)) i
    simp only [MvPolynomial.coeff_monomial,tableIndex_injective.eq_iff]
    by_cases h : a.1 = k <;> simp [h,column_eq]

theorem coefficient_zero_iff (l : Poly.Table n) (k : Multi n) :
    Power.read (Poly.coeff l k) = 0 ↔
      ∀ i, (system (ofTable l) i).coeff (tableIndex k) = 0 := by
  constructor
  · intro h i
    apply Rat.cast_injective (α := ℝ)
    rw [coefficient_ofTable,h,map_zero,Pi.zero_apply,Rat.cast_zero]
  intro h
  apply (sep n).symm.injective
  funext i
  rw [← coefficient_ofTable, h i,map_zero,Pi.zero_apply,Rat.cast_zero]

theorem degree_le_iff (l : Poly.Table n) (d : ℕ) :
    (∀ k, d < degree k → Power.read (Poly.coeff l k) = 0) ↔
      ∀ i, (system (ofTable l) i).totalDegree ≤ d := by
  constructor
  · intro h i
    apply Finset.sup_le
    intro k hk
    obtain ⟨a,rfl⟩ := tableIndex_surjective k
    rw [tableIndex_degree]
    by_contra! hd
    exact (MvPolynomial.mem_support_iff.mp hk) ((coefficient_zero_iff l a).mp (h a hd) i)
  intro h k hk
  apply (coefficient_zero_iff l k).mpr
  intro i
  by_contra hn
  have ht := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hn)
  rw [tableIndex_degree] at ht
  exact hk.not_ge (ht.trans (h i))

theorem exactDegree_iff (l : Poly.Table n) {d : ℕ} (hd : 0 < d) :
    Poly.ExactDegree d l ↔
      (∀ i, (system (ofTable l) i).totalDegree ≤ d) ∧
      ∃ i, (system (ofTable l) i).totalDegree = d := by
  constructor
  · rintro ⟨h,k,hk,hne⟩
    have hb := (degree_le_iff l d).mp h
    rw [Ne,coefficient_zero_iff] at hne
    obtain ⟨i,hi⟩ := not_forall.mp hne
    have ht := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hi)
    rw [tableIndex_degree,hk] at ht
    exact ⟨hb,i,(hb i).antisymm ht⟩
  rintro ⟨h,i,hi⟩
  have hb := (degree_le_iff l d).mpr h
  refine ⟨hb,?_⟩
  by_contra! hn
  have hl : (system (ofTable l) i).totalDegree ≤ d-1 := by
    apply (degree_le_iff l (d-1)).mp _ i
    intro k hk
    rcases lt_or_eq_of_le (show d ≤ degree k by omega) with hlt|he
    · exact hb k hlt
    exact hn k he.symm
  omega

theorem exactDegree_toTable (l : Field (n+2)) {d : ℕ} (hd : 0 < d) :
    Poly.ExactDegree d (toTable l) ↔
      (∀ i, (system l i).totalDegree ≤ d) ∧ ∃ i, (system l i).totalDegree = d := by
  rw [exactDegree_iff _ hd,system_toTable]

theorem eval_zero_iff (l : Poly.Table n) :
    Poly.eval l 0 = 0 ↔ ∀ i, (system (ofTable l) i).coeff 0 = 0 := by
  have h (i : Fin (n+2)) :
      (sep n).symm (Poly.eval l 0) i = ((system (ofTable l) i).coeff 0 : ℝ) := by
    rw [realization l 0 i,map_zero,MvPolynomial.aeval_zero,MvPolynomial.constantCoeff_eq]
    rfl
  constructor
  · intro he i
    apply Rat.cast_injective (α := ℝ)
    rw [← h,he,map_zero,Pi.zero_apply,Rat.cast_zero]
  intro he
  apply (sep n).symm.injective
  funext i
  rw [h,he,map_zero,Pi.zero_apply,Rat.cast_zero]

theorem encoded_pr (n : ℕ) :
    Primrec (fun l : Field (n+2) => Poly.encode (toTable l)) :=
  (Poly.encode_pr n).comp (toTable_pr n)

theorem domain_encoded_iff (l : Field (n+2)) {d : ℕ} (hd : 0 < d) :
    Poly.Domain n d (Poly.encode (toTable l)) ↔
      (∀ i, (system l i).coeff 0 = 0) ∧ (∀ i, (system l i).totalDegree ≤ d) ∧
        ∃ i, (system l i).totalDegree = d := by
  rw [Poly.Domain,Poly.field,Poly.decode_encode,eval_zero_iff,system_toTable,exactDegree_toTable _ hd]

end Stability.Endpoint.Code
