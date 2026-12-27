import Stability.Section11.AverageFormula

/-! The finite Lyapunov inequalities are primitive recursive in the
order and the finite table. This uses unrestricted real coefficients. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

open QE (Row DNF atom ind neg opposite)

theorem power_pr : Primrec₂ power :=
  Primrec.nat_iterate (h := fun z : Row × ℕ => QE.mul z.1) .snd (.const QE.one)
    (QE.mul_pr.comp (Primrec.fst.comp .fst) .snd).to₂

theorem lower_pr (n : ℕ) : Primrec₂ (lower n) := by
  have hz := Primrec.fst (α := Prefix × Row) (β := Letter n)
  have hp := power_pr.comp (QE.ind_pr.comp (Primrec.fin_val.comp .snd))
    (order_pr.comp (Primrec.fst.comp hz))
  have ht := Primrec.list_append.comp (QE.mul_pr.comp (.const (margin n)) hp)
    (QE.neg_pr.comp (Primrec.snd.comp hz))
  exact QE.allOf_pr.comp (Primrec.list_map (g := fun (z : Prefix × Row) (i : Letter n) =>
    opposite (atom (QE.mul (margin n) (power (ind i.val) (order z.1)) ++ neg z.2) 1))
    (.const Finset.univ.toList)
    (QE.opposite_pr.comp (QE.atom_pr.comp ht (.const 1))).to₂)

theorem clause_pr (n : ℕ) : Primrec (clause n) := by
  have hp := Primrec.fst.comp (candidate_pr n)
  have hq := Primrec.snd.comp (candidate_pr n)
  exact QE.meet_pr.comp (Primrec.list_append.comp (.const _) (QE.atom_pr.comp hp (.const 0)))
    (Primrec.list_append.comp (.const _) (QE.meet_pr.comp ((lower_pr n).comp .id hp)
      ((lower_pr n).comp .id (QE.neg_pr.comp hq))))

theorem formula_pr (n : ℕ) : Primrec (formula n) :=
  QE.meet_pr.comp (.const _) (QE.every_pr.comp (.const _) (clause_pr n))

end Stability.Average.Words
