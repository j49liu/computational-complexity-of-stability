import Stability.Section11.QEScalar

/-! Primitive-recursive operations for selecting one factor of
a repeated-variable monomial. Each contribution has multiplicity
equal to the number of copies of the variable. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw
open Scalar.Numeric QE

theorem count_pr : Primrec₂ (fun (w : List ℕ) i => w.count i) := by
  let f (z : List ℕ × ℕ) (p : ℕ × ℕ) := p.2 + if p.1 = z.2 then 1 else 0
  have hf : Primrec₂ f :=
    (Primrec.nat_add.comp (Primrec.snd.comp .snd) (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .fst)) (.const 1) (.const 0))).to₂
  apply (Primrec.list_foldr (h := f) .fst (.const 0) hf).to₂.of_eq
  intro w i
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [f,List.foldr_cons,List.count_cons,beq_iff_eq] at *
    rw [ih]

theorem erase_pr : Primrec₂ (fun (w : List ℕ) i => w.erase i) := by
  let f (z : List ℕ × ℕ) (p : ℕ × List ℕ × List ℕ) :=
    if p.1 = z.2 then p.2.1 else p.1 :: p.2.2
  have hf : Primrec₂ f :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .fst))
      (Primrec.fst.comp (Primrec.snd.comp .snd))
      (Primrec.list_cons.comp (Primrec.fst.comp .snd)
        (Primrec.snd.comp (Primrec.snd.comp .snd)))).to₂
  apply (Primrec.list_rec (h := f) .fst (.const []) hf).to₂.of_eq
  intro w i
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (if a = i then w else a :: List.recOn w _ _) = _
    simp only [List.erase_cons,beq_iff_eq,f] at *
    rw [ih]

end Stability.Moments.Polynomial.Raw
