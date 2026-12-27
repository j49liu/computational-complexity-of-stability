import Stability.Section10.MomentExpansion
import Stability.Section10.MomentRows
import Stability.Section10.MomentRaw

/-! No degree or support test on the input is needed. The
substitution of one word agrees with the moment variable of its
multiset. A variable index outside the input dimension gives zero. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

open MvPolynomial
variable {n D : ℕ} {L : Table} {e : Coord (Fin n) D ≃ Fin L.length} {u : Lookup}

structure Correct (u : Lookup) {L : Table} (e : Coord (Fin n) D ≃ Fin L.length) : Prop where
  key : ∀ m, (L.get (e m) : Multiset ℕ) = m.val.index.map Fin.val
  variableOf_eq : ∀ (w : List ℕ) (m : Multiset (Fin n)), m.map Fin.val = ↑w →
    poly L.length (u L w) = rename e (variableOf D m)
  invalid : ∀ (w : List ℕ) (i : ℕ), i ∈ w → n ≤ i → poly L.length (u L w) = 0

namespace Correct
variable (h : Correct u e)
include h

theorem one_word (w : List ℕ) :
    poly L.length (u L w) = rename e (linear D (word n w)) := by
  by_cases hv : ∀ i ∈ w, i < n
  · obtain ⟨m,hm,he⟩ := word_monomial hv
    rw [he,linear_term,h.variableOf_eq w m hm]
  push Not at hv
  obtain ⟨i,hi,hn⟩ := hv
  rw [word_invalid hi hn,linear_zero,map_zero,h.invalid w i hi hn]

theorem replace (p : Row) :
    poly L.length (substitute u L p) = rename e (linear D (poly n p)) := by
  induction p with
  | nil => simp [substitute,linear_zero]
  | cons a p ih =>
    obtain ⟨w,q⟩ := a
    rw [show substitute u L ((w,q)::p) =
      QE.mul (QE.unit q) (u L w) ++ substitute u L p by rfl]
    rw [poly_append,poly_mul,poly_unit,ih,h.one_word,poly_cons,linear_add,linear_scale,
      map_add,map_mul,rename_C]

end Correct

end Stability.Moments.Polynomial.Raw

