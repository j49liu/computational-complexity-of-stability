import Stability.Section11.AverageSlope

/-! Uniform computation of the two polynomial rows from a Taylor prefix. -/
noncomputable section
namespace Stability.Average.Words
open Plane Pad Power
variable {n : ℕ}

theorem add_pr : Primrec₂ add :=
  ((Primrec.list_append.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂

theorem times_pr : Primrec₂ times :=
  ((QE.mul_pr.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
    (Primrec.list_append.comp (QE.mul_pr.comp (Primrec.fst.comp .fst) (Primrec.snd.comp .snd))
      (QE.mul_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .fst)))).to₂

theorem letter_pr (n : ℕ) : Primrec₂ (letter (n := n)) :=
  ((QE.ind_pr.comp (Primrec.fin_val.comp .snd)).pair (Primrec.fin_app.comp .fst .snd)).to₂

theorem product_pr (n : ℕ) : Primrec₂ (product (n := n)) :=
  Primrec.list_foldr (h := fun (z : Columns n × Word n) (a : Letter n × Pair) =>
    times (letter z.1 a.1) a.2) .snd (.const _)
    (times_pr.comp ((letter_pr n).comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem piece_pr (n : ℕ) : Primrec₂ (piece (n := n)) :=
  (times_pr.comp ((product_pr n).comp .fst .snd)
    ((QE.ind_pr.comp ((slot_pr n).comp .snd)).pair (.const []))).to₂

theorem total_pr (n : ℕ) : Primrec₂ (total (n := n)) :=
  Primrec.list_foldr (h := fun (z : Columns n × List (Word n)) (p : Word n × Pair) =>
    add (piece z.1 p.1) p.2) .snd (.const _)
    (add_pr.comp ((piece_pr n).comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂

theorem candidate_pr (n : ℕ) : Primrec (candidate n) :=
  (total_pr n).comp (columns_pr n) ((through_pr n).comp order_pr)

end Stability.Average.Words
