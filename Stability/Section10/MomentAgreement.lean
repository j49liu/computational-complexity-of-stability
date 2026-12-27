import Stability.Section10.MomentContributions

/-! The computed rows coincide with the moment field after numbering
its coordinates by the table of monomials. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

open MvPolynomial
variable {n D : ℕ} {L : Table} {e : Coord (Fin n) D ≃ Fin L.length} {u : Lookup}

theorem poly_range (r : ℕ) (n : ℕ) (f : ℕ → Row) :
    poly r ((List.range n).flatMap f) = ∑ i : Fin n, poly r (f i.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => poly r (f i)),← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  generalize List.range n = I
  induction I with
  | nil => simp
  | cons a l ih => simp [ih]

namespace Correct
variable (h : Correct u e)
include h

theorem agree_row (p : List Row) (m : Coord (Fin n) D) :
    poly L.length (outputRow u (n,p,L) (L.get (e m))) =
      rename e (compile D (field n p) m) := by
  have hc : (L.get (e m)).length = m.val.index.card := by
    simpa using congrArg Multiset.card (h.key m)
  rw [outputRow,poly_append,poly_range,poly_neg,poly_mul,poly_unit,rational_nat,h.own,hc,
    compile,map_sub,map_mul,rename_C,map_sum,sub_eq_add_neg]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => h.summand p m i)

theorem agree (p : List Row) (m : Coord (Fin n) D) :
    field L.length (output u (n,p,L)) (e m) = rename e (compile D (field n p) m) := by
  rw [← h.agree_row p m,field,output]
  have hl : (e m).val < (L.map (outputRow u (n,p,L))).length := by
    rw [List.length_map]
    exact (e m).isLt
  rw [List.getElem?_eq_getElem hl,List.getElem_map]
  rfl

end Correct

end Stability.Moments.Polynomial.Raw

