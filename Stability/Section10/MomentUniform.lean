import Stability.Section10.MomentTheorem
import Stability.Section10.MomentAgreement
import Stability.Section10.MomentLookup

/-! # The uniform quadratic compiler in Theorem 10.1

The compiler receives the dimension, the degree bound and the
coefficient lists together. It computes the output dimension as the
number of rows. No numbering of the moment variables is an input. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

open MvPolynomial

def translate (z : ℕ × ℕ × List Row) : List Row :=
  output lookup (z.1,z.2.2,table z.1 z.2.1)

theorem translate_pr : Primrec translate :=
  (output_pr lookup_pr).comp (Primrec.fst.pair ((Primrec.snd.comp .snd).pair
    (table_pr.comp .fst (Primrec.fst.comp .snd))))

theorem translate_length (n D : ℕ) (p : List Row) :
    (translate (n,D,p)).length = (n+D).choose D - 1 := by
  obtain ⟨e,_⟩ := correct n D
  simpa only [translate,output,List.length_map] using length_of_numbering e

theorem uniform_quadratic_lift :
    ∃ g : ℕ × ℕ × List Row → List Row, Primrec g ∧
      ∀ n D : ℕ, 0 < n → 2 ≤ D →
      ∃ (m : ℕ) (_ : m = (n+D).choose D - 1) (e : Coord (Fin n) D ≃ Fin m),
      ∀ p : List Row, (g (n,D,p)).length = m ∧
      ((∀ i, (field n p i).totalDegree ≤ D) → original (field n p) 0 = 0 →
        HasFDerivAt (𝕜 := ℝ) (original (field n p)) 0 0 →
        (∀ i, (field m (g (n,D,p)) i).totalDegree ≤ 2) ∧
        (∃ i, (field m (g (n,D,p)) i).totalDegree = 2) ∧
        Lift D (field n p) (original (field m (g (n,D,p)))) (changeIndex e)) := by
  refine ⟨translate,translate_pr,fun n D hn hd => ?_⟩
  obtain ⟨e,h⟩ := correct n D
  refine ⟨_,length_of_numbering e,e,fun p =>
    ⟨(translate_length n D p).trans (length_of_numbering e).symm,fun hf h₀ hz => ?_⟩⟩
  have he (i) :
      (field (table n D).length (translate (n,D,p)) (e i)).totalDegree =
        (compile D (field n p) i).totalDegree := by
    rw [translate,h.agree]
    exact MvPolynomial.totalDegree_renameEquiv e _
  refine ⟨?_,⟨_,(he _).trans (degree_of_zero_derivative hd hz ⟨0,hn⟩)⟩,
    lift_of_formula hd hf h₀ hz _ (reindex e _ (h.agree p))⟩
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact (he j).trans_le (quadratic _ _ _)

end Stability.Moments.Polynomial.Raw

