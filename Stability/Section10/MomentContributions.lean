import Stability.Section10.MomentSubstitute

/-! Each factor selected by a natural-number index contributes
its multiplicity times the product in the moment equation. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

open MvPolynomial
variable {n D : ℕ} {L : Table} {e : Coord (Fin n) D ≃ Fin L.length} {u : Lookup}

namespace Correct
variable (h : Correct u e)
include h

theorem summand (p : List Row) (m : Coord (Fin n) D) (i : Fin n) :
    poly L.length (contribution u (n,p,L) (L.get (e m)) i.val) =
      rename e (C (m.val.index.count i : ℚ) *
        (linear D (field n p i) + variableOf D {i}) *
        variableOf D (m.val.index.erase i)) := by
  have hm := h.key m
  have hc : (L.get (e m)).count i.val = m.val.index.count i := by
    rw [← Multiset.coe_count,hm,Multiset.count_map_eq_count' _ _ Fin.val_injective]
  have hd : (m.val.index.erase i).map Fin.val =
      ((L.get (e m)).erase i.val : Multiset ℕ) := by
    rw [Multiset.map_erase _ Fin.val_injective,← hm,Multiset.coe_erase]
  have hs := h.variableOf_eq [i.val] {i} (by simp)
  simp only [contribution,poly_mul,poly_unit,poly_append,rational_nat,h.replace,
    hc,hs,h.variableOf_eq _ _ hd,map_mul,map_add,rename_C,field,List.getD_eq_getElem?_getD]

theorem own (m : Coord (Fin n) D) :
    poly L.length (u L (L.get (e m))) = rename e (X m) := by
  rw [h.variableOf_eq _ _ (h.key m).symm]
  simp [variableOf,m.property,m.val.bound,coord]

end Correct

end Stability.Moments.Polynomial.Raw

