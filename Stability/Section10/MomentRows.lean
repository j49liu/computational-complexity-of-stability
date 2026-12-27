import Stability.Section10.MomentWordOps

/-! One compiler with dimension, degree and rational rows as data.
Its only operation on coordinate labels is a lookup in the table. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

abbrev Table := List (List ℕ)
abbrev Lookup := Table → List ℕ → Row
abbrev Args := ℕ × List Row × Table

variable (u : Lookup)

def substitute (L : Table) (p : Row) : Row :=
  p.flatMap fun a => QE.mul (QE.unit a.2) (u L a.1)

def contribution (z : Args) (w : List ℕ) (i : ℕ) : Row :=
  QE.mul (QE.mul (QE.unit (natQ (w.count i)))
    (substitute u z.2.2 (z.2.1.getD i []) ++ u z.2.2 [i])) (u z.2.2 (w.erase i))

def outputRow (z : Args) (w : List ℕ) : Row :=
  (List.range z.1).flatMap (contribution u z w) ++
    QE.neg (QE.mul (QE.unit (natQ w.length)) (u z.2.2 w))

def output (z : Args) : List Row := z.2.2.map (outputRow u z)

variable {u} (h : Primrec₂ u)
include h

theorem substitute_pr : Primrec₂ (substitute u) :=
  Primrec.list_flatMap (g := fun z : Table × Row => fun a : Term =>
    QE.mul (QE.unit a.2) (u z.1 a.1)) .snd
    (mul_pr.comp (unit_pr.comp (Primrec.snd.comp .snd))
      (h.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))).to₂

theorem contribution_pr :
    Primrec₂ (fun z : Args × List ℕ => contribution u z.1 z.2) := by
  have ha := Primrec.fst (α := Args × List ℕ) (β := ℕ)
  have hi := Primrec.snd (α := Args × List ℕ) (β := ℕ)
  have hw := Primrec.snd.comp ha
  have hs := Primrec.snd.comp (Primrec.fst.comp ha)
  have hL := Primrec.snd.comp hs
  have hb := (Primrec.list_getD []).comp (Primrec.fst.comp hs) hi
  exact (mul_pr.comp (mul_pr.comp (unit_pr.comp (natQ_pr.comp (count_pr.comp hw hi)))
    (Primrec.list_append.comp ((substitute_pr h).comp hL hb)
      (h.comp hL (Primrec.list_cons.comp hi (.const [])))))
    (h.comp hL (erase_pr.comp hw hi))).to₂

theorem outputRow_pr : Primrec₂ (outputRow u) := by
  have hz := Primrec.fst (α := Args) (β := List ℕ)
  have hw := Primrec.snd (α := Args) (β := List ℕ)
  have hh := Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp hz))
    (contribution_pr h)
  exact (Primrec.list_append.comp hh (neg_pr.comp (mul_pr.comp
    (unit_pr.comp (natQ_pr.comp (Primrec.list_length.comp hw)))
    (h.comp (Primrec.snd.comp (Primrec.snd.comp hz)) hw)))).to₂

theorem output_pr : Primrec (output u) :=
  Primrec.list_map (Primrec.snd.comp .snd) (outputRow_pr h)

end Stability.Moments.Polynomial.Raw
