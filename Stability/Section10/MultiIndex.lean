import Stability.Section10.Moments

/-! # Counting the moment coordinates

A multi-index is represented by the multiset of its letters. Padding
with a slack letter identifies indices of size at most D with multisets
of size D on one additional letter. The empty index is a constant. -/
noncomputable section
namespace Stability.Moments

structure Bounded (ι : Type) (D : ℕ) where
  index : Multiset ι
  bound : index.card ≤ D

abbrev Coord (ι : Type) (D : ℕ) := {m : Bounded ι D // m.index ≠ 0}
abbrev State (ι : Type) (D : ℕ) := Coord ι D → ℝ

namespace Bounded
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

def pad (m : Bounded ι D) : Option ι → ℕ
  | none => D - m.index.card
  | some i => m.index.count i

theorem pad_sum (m : Bounded ι D) : ∑ i, pad m i = D := by
  rw [Fintype.sum_option]
  simp only [pad]
  rw [Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _),Nat.sub_add_cancel m.bound]

def unpad (f : Option ι → ℕ) (h : ∑ i, f i = D) : Bounded ι D :=
  ⟨Finsupp.toMultiset (Finsupp.equivFunOnFinite.symm (fun i => f (some i))),by
    rw [Fintype.sum_option] at h
    rw [Finsupp.card_toMultiset,Finsupp.sum_fintype _ _ (by simp)]
    simpa using (show ∑ i, f (some i) ≤ D by omega)⟩

theorem count_unpad (f : Option ι → ℕ) (h : ∑ i, f i = D) (i : ι) :
    (unpad f h).index.count i = f (some i) := by simp [unpad]

def equiv : Bounded ι D ≃ Sym (Option ι) D :=
  Equiv.trans (β := {f : Option ι → ℕ // ∑ i, f i = D})
    { toFun := fun m => ⟨m.pad,m.pad_sum⟩
      invFun := fun f => unpad f.val f.property
      left_inv := by
        intro m
        have he : (unpad m.pad m.pad_sum).index = m.index := by
          ext i
          rw [count_unpad,pad]
        exact (show ∀ a b : Bounded ι D, a.index = b.index → a = b by
          rintro ⟨a,ha⟩ ⟨b,hb⟩ he
          cases he
          rfl) _ _ he
      right_inv := by
        rintro ⟨f,h⟩
        apply Subtype.ext
        funext i
        change pad (unpad f h) i = f i
        cases i with
        | some i => exact count_unpad f h i
        | none =>
          have he := (unpad f h).pad_sum
          have hf := h
          rw [Fintype.sum_option] at he hf
          simp only [pad,count_unpad] at he ⊢
          omega }
    (Sym.equivNatSumOfFintype (Option ι) D).symm

instance : Fintype (Bounded ι D) := Fintype.ofEquiv (Sym (Option ι) D) equiv.symm

theorem card (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    Fintype.card (Bounded ι D) = (Fintype.card ι + D).choose D := by
  rw [Fintype.card_congr equiv,Sym.card_sym_eq_choose,Fintype.card_option]
  congr 1
  omega

end Bounded

theorem dimension (ι : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) :
    Fintype.card (Coord ι D) = (Fintype.card ι + D).choose D - 1 := by
  have : Unique {m : Bounded ι D // m.index = 0} :=
    { default := ⟨⟨0,by simp⟩,rfl⟩
      uniq := by
        rintro ⟨⟨m,h⟩,hm⟩
        change m = 0 at hm
        subst m
        rfl }
  rw [Fintype.card_subtype_compl (fun m : Bounded ι D => m.index = 0),
    Bounded.card,show Fintype.card {m : Bounded ι D // m.index = 0} = 1 from Fintype.card_unique]

end Stability.Moments
