import Stability.Section10.RationalLift

/-! # The degree-two coefficient cannot cancel

In the row indexed by 2 eᵢ, the square of the coordinate indexed by
eᵢ has coefficient 2 whenever the i-th component of the original
field has no linear xᵢ term. -/
noncomputable section
namespace Stability.Moments.Polynomial
open MvPolynomial

variable {ι : Type} [DecidableEq ι] {D : ℕ}

def unit (hd : 2 ≤ D) (i : ι) : Coord ι D :=
  coord {i} (by simp; omega) (by simp)

def twice (hd : 2 ≤ D) (i : ι) : Coord ι D :=
  coord (i ::ₘ ({i} : Multiset ι)) (by simpa) (by simp)

theorem unit_symbol (hd : 2 ≤ D) (i : ι) :
    variableOf D {i} = X (unit hd i) := by
  have h : 1 ≤ D := by omega
  simp [variableOf,h,unit]

theorem linear_coeff (hd : 2 ≤ D) (i : ι) (p : Poly ι)
    (h : p.coeff (Finsupp.single i 1) = 0) :
    (linear D p).coeff (Finsupp.single (unit hd i) 1) = 0 := by
  classical
  rw [linear,coeff_sum]
  apply Finset.sum_eq_zero
  intro α hα
  rw [coeff_C_mul]
  have hn : α.toMultiset ≠ ({i} : Multiset ι) := by
    intro he
    have ha := congrArg Multiset.toFinsupp he
    rw [Finsupp.toMultiset_toFinsupp,Multiset.toFinsupp_singleton] at ha
    exact (mem_support_iff.mp hα) (ha.symm ▸ h)
  unfold variableOf
  split_ifs with h₀ hD
  · have ne := (Finsupp.single_ne_zero (a := unit hd i) (b := (1:ℕ)).mpr one_ne_zero).symm
    simp [coeff_one,ne]
  · have ne : coord α.toMultiset hD h₀ ≠ unit hd i := fun he =>
      hn (congrArg (fun x : Coord ι D => x.val.index) he)
    simp [coeff_X,Finsupp.single_left_inj one_ne_zero,ne]
  simp

variable [Fintype ι]

theorem twice_eq (hd : 2 ≤ D) (i : ι) (f : ι → Poly ι) :
    compile D f (twice hd i) =
      C (2:ℚ) * ((linear D (f i) + X (unit hd i)) * X (unit hd i)) -
        C (2:ℚ) * X (twice hd i) := by
  rw [compile,Finset.sum_eq_single i]
  · have he : (twice hd i).val.index = i ::ₘ ({i} : Multiset ι) := rfl
    rw [he,Multiset.erase_cons_head,unit_symbol hd,mul_assoc]
    norm_num
  · intro j _ hj
    have he : (twice hd i).val.index.count j = 0 := by
      simp [twice,coord,hj]
    rw [he]
    simp
  simp

theorem square_coeff (hd : 2 ≤ D) (i : ι) (f : ι → Poly ι)
    (hf : (f i).coeff (Finsupp.single i 1) = 0) :
    (compile D f (twice hd i)).coeff (Finsupp.single (unit hd i) 2) = 2 := by
  have hz : (X (twice hd i) : Poly (Coord ι D)).coeff
      (Finsupp.single (unit hd i) 2) = 0 := by
    by_contra hn
    have hm := le_totalDegree (mem_support_iff.mpr hn)
    rw [totalDegree_X,Finsupp.sum_single_index (by simp)] at hm
    norm_num at hm
  rw [twice_eq hd,coeff_sub,coeff_C_mul,coeff_C_mul,hz]
  rw [show Finsupp.single (unit hd i) 2 =
      Finsupp.single (unit hd i) 1 + Finsupp.single (unit hd i) 1 from Finsupp.single_add (unit hd i) (1 : ℕ) 1,
    coeff_mul_X]
  simp [linear_coeff hd i (f i) hf]

theorem exact_degree (hd : 2 ≤ D) (i : ι) (f : ι → Poly ι)
    (hf : (f i).coeff (Finsupp.single i 1) = 0) :
    (compile D f (twice hd i)).totalDegree = 2 := by
  apply (quadratic _ _ _).antisymm
  have hn := square_coeff hd i f hf
  have hm := le_totalDegree (mem_support_iff.mpr (hn.trans_ne (by norm_num)))
  rw [Finsupp.sum_single_index (by simp)] at hm
  exact hm

end Stability.Moments.Polynomial
