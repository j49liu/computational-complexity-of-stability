import Stability.Section10.RationalLift

/-! # Finite coefficient tables for the moment lift

All multi-indices of degree at most D occur exactly once, including
the empty multi-index. Thus the linear substitution in the quadratic
compiler uses a fixed summation domain even when a coefficient vanishes. -/
noncomputable section
namespace Stability.Moments.Polynomial
open MvPolynomial

variable {ι : Type} [DecidableEq ι] {D : ℕ}

theorem table_index_injective :
    Function.Injective (fun m : Bounded ι D => Multiset.toFinsupp m.index) := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ h
  have hab : a = b := Multiset.toFinsupp.injective h
  subst b
  rfl

variable [Fintype ι] {p : Poly ι}

theorem sum_table {M : Type} [AddCommMonoid M] (hp : p.totalDegree ≤ D)
    (g : (ι →₀ ℕ) → ℚ → M) (hg : ∀ α, g α 0 = 0) :
    ∑ α ∈ p.support, g α (p.coeff α) =
      ∑ m : Bounded ι D, g (Multiset.toFinsupp m.index)
        (p.coeff (Multiset.toFinsupp m.index)) := by
  let i := fun m : Bounded ι D => Multiset.toFinsupp m.index
  have hs : p.support ⊆ Finset.univ.image i := by
    intro α hα
    have hm : α.toMultiset.card ≤ D := by
      rw [Finsupp.card_toMultiset]
      exact (le_totalDegree hα).trans hp
    exact Finset.mem_image.mpr ⟨⟨α.toMultiset,hm⟩,Finset.mem_univ _,
      Finsupp.toMultiset_toFinsupp α⟩
  apply (Finset.sum_subset hs ?_).trans
  · exact Finset.sum_image (show Function.Injective i from table_index_injective).injOn
  intro α _ hα
  have hz : p.coeff α = 0 := by simpa [mem_support_iff] using hα
  rw [hz,hg]

theorem linear_table (hp : p.totalDegree ≤ D) :
    linear D p = ∑ m : Bounded ι D, C (p.coeff (Multiset.toFinsupp m.index)) *
      variableOf D m.index := by
  simpa only [linear,Multiset.toFinsupp_toMultiset] using
    sum_table hp (fun α c => C c * variableOf D α.toMultiset) (by simp)

def ofTable (a : Bounded ι D → ℚ) : Poly ι :=
  ∑ m, MvPolynomial.monomial (Multiset.toFinsupp m.index) (a m)

theorem ofTable_degree (a : Bounded ι D → ℚ) : (ofTable a).totalDegree ≤ D := by
  unfold ofTable
  apply totalDegree_finsetSum_le
  intro m _
  by_cases h : a m = 0
  · simp [h]
  rw [totalDegree_monomial _ h]
  change (Multiset.toFinsupp m.index).sum (fun _ => id) ≤ D
  rw [← Finsupp.card_toMultiset,Multiset.toFinsupp_toMultiset]
  exact m.bound

theorem coeff_ofTable (a : Bounded ι D → ℚ) (m : Bounded ι D) :
    (ofTable a).coeff (Multiset.toFinsupp m.index) = a m := by
  rw [ofTable,coeff_sum,Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro n _ hn
    have hne : Multiset.toFinsupp n.index ≠ Multiset.toFinsupp m.index :=
      fun h => hn (table_index_injective h)
    simp [coeff_monomial,hne]
  · simp

theorem ofTable_coeff (hp : p.totalDegree ≤ D) :
    ofTable (fun m : Bounded ι D => p.coeff (Multiset.toFinsupp m.index)) = p := by
  exact ((p.as_sum).trans (sum_table hp (fun α c => MvPolynomial.monomial α c) (by simp))).symm

def tableEquiv (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    {p : Poly ι // p.totalDegree ≤ D} ≃ (Bounded ι D → ℚ) where
  toFun p m := p.val.coeff (Multiset.toFinsupp m.index)
  invFun a := ⟨ofTable a,ofTable_degree a⟩
  left_inv p := Subtype.ext (ofTable_coeff p.property)
  right_inv a := funext (coeff_ofTable a)

theorem linear_ofTable (a : Bounded ι D → ℚ) :
    linear D (ofTable a) = ∑ m : Bounded ι D, C (a m) * variableOf D m.index := by
  rw [linear_table (ofTable_degree a)]
  simp only [coeff_ofTable]


/-- The substitution already ignores monomials above the chosen degree.
This equality lets the compiler operate on arbitrary input rows. -/
theorem linear_table_unrestricted (D : ℕ) (p : Poly ι) :
    linear D p = ∑ m : Bounded ι D, C (p.coeff (Multiset.toFinsupp m.index)) *
      variableOf D m.index := by
  let i := fun m : Bounded ι D => Multiset.toFinsupp m.index
  let S := Finset.univ.image i
  let g (α : ι →₀ ℕ) := C (p.coeff α) * variableOf D α.toMultiset
  have h₁ : ∑ α ∈ p.support, g α = ∑ α ∈ p.support ∪ S, g α := by
    apply Finset.sum_subset Finset.subset_union_left
    intro α _ hα
    have hz : p.coeff α = 0 := by simpa [mem_support_iff] using hα
    simp [g,hz]
  have h₂ : ∑ α ∈ S, g α = ∑ α ∈ p.support ∪ S, g α := by
    apply Finset.sum_subset Finset.subset_union_right
    intro α _ hα
    have hd : ¬α.toMultiset.card ≤ D := fun hm => hα <| Finset.mem_image.mpr
      ⟨⟨α.toMultiset,hm⟩,Finset.mem_univ _,Finsupp.toMultiset_toFinsupp α⟩
    have hn : α.toMultiset ≠ 0 := fun hz => hd (by simp [hz])
    simp only [g,variableOf,dite_eq_right hn,dite_eq_right hd,mul_zero]
  have h₃ : ∑ α ∈ S, g α = ∑ m : Bounded ι D, g (i m) :=
    Finset.sum_image (show Function.Injective i from table_index_injective).injOn
  exact (h₁.trans h₂.symm).trans (h₃.trans (by simp [g,i]))

end Stability.Moments.Polynomial

