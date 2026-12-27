import Stability.Section02.LineSeries

/-! # Sparse scalar polynomial lists

The coefficient list may repeat powers or cancel. The map to two
coordinates puts each listed term on both axes, so after cancellation
the new field is still the diagonal product. -/
noncomputable section
namespace Stability.Line.Polynomial
open Plane Pad Power Euler Scalar Numeric Rates

abbrev Table := List (ℕ × QCode)

def decode (e : ℕ) : Table :=
  (@Encodable.decode Table Primcodable.toEncodable e).getD []

def eval (l : Table) (x : ℝ) := (l.map fun p => x^p.1 * val p.2).sum

def field (e : ℕ) := eval (decode e)

def Domain (e : ℕ) := field e 0 = 0

private def column (a b : QCode) : VectorCode 0 :=
  (Encodable.encode (a,b),fun _ => natQ 0)

private def insert (p : ℕ × QCode) (l : Poly.Table 0) : Poly.Table 0 :=
  (axis 0 p.1,column p.2 (natQ 0)) :: (axis 1 p.1,column (natQ 0) p.2) :: l

def duplicate (l : Table) := l.foldr insert []
def index (e : ℕ) := Poly.encode (duplicate (decode e))

private theorem column_pr : Primrec₂ column :=
  ((Primrec.encode.comp (Primrec.fst.pair .snd)).pair (.const _)).to₂

private theorem insert_pr : Primrec₂ insert := by
  have hk := Primrec.fst.comp (Primrec.fst (α := ℕ × QCode) (β := Poly.Table 0))
  have hv := Primrec.snd.comp (Primrec.fst (α := ℕ × QCode) (β := Poly.Table 0))
  have hl : Primrec (fun p : (ℕ × QCode) × Poly.Table 0 => axis 0 p.1.1) :=
    (hk.pair (.const 0)).pair (.const _)
  have hr : Primrec (fun p : (ℕ × QCode) × Poly.Table 0 => axis 1 p.1.1) :=
    ((Primrec.const 0).pair hk).pair (.const _)
  exact (Primrec.list_cons.comp (hl.pair (column_pr.comp hv (.const _)))
    (Primrec.list_cons.comp (hr.pair (column_pr.comp (.const _) hv)) .snd)).to₂

theorem index_pr : Primrec index := by
  have hd : Primrec decode := Primrec.option_getD.comp .decode (.const _)
  have hp : Primrec duplicate :=
    Primrec.list_foldr (h := fun _ (p : (ℕ × QCode) × Poly.Table 0) => insert p.1 p.2)
      .id (.const []) (insert_pr.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  exact (Poly.encode_pr _).comp (hp.comp hd)

theorem duplicate_eval (l : Table) : Poly.eval (duplicate l) = Line.field (eval l) := by
  induction l with
  | nil =>
    funext x
    apply Prod.ext
    · funext i
      simp [Poly.eval,duplicate,Line.field,eval,pair]
    exact Subsingleton.elim _ _
  | cons p l ih =>
    funext x
    change monomial x (axis 0 p.1) • Power.read (column p.2 (natQ 0)) +
      (monomial x (axis 1 p.1) • Power.read (column (natQ 0) p.2) +
      Poly.eval (duplicate l) x) = _
    rw [ih,mono_axis,mono_axis]
    apply Prod.ext
    · funext i
      fin_cases i <;> simp [Line.field,pair,eval,Power.read,column,-Encodable.encode_prod_val]
    exact Subsingleton.elim _ _

theorem realizes (e : ℕ) : Poly.field 0 (index e) = Line.field (field e) := by
  rw [Poly.field,index,Poly.decode_encode,duplicate_eval]
  rfl

set_option maxHeartbeats 600000 in
def program : Program 0 where
  coeff e := (Poly.program 0).coeff (index e)
  cutoff e := (Poly.program 0).cutoff (index e)
  coeff_re := by
    have hf := Primrec.fst (α := ℕ) (β := Multi 0 × VectorCode 0)
    have h := pre (Poly.program 0).coeff_re ((index_pr.comp hf).pair .snd)
    exact h
  cutoff_re := by
    have hf := Primrec.fst (α := ℕ) (β := ℕ × ℕ × ℕ)
    have h := pre (Poly.program 0).cutoff_re ((index_pr.comp hf).pair .snd)
    exact h

theorem name (e : ℕ) : ∃ A, ExactName program e A (Line.field (field e)) := by
  rw [← realizes]
  have h := Poly.name 0 (index e)
  exact ⟨_,h.represents,h.get,h.exactCoeff,h.stop,h.tail⟩

theorem upper :
    Upper PiThree Domain (fun e => ODE.LS (field e)) ∧
    Upper SigmaThree Domain (fun e => ODE.LAS (field e)) ∧
    Upper PiTwo Domain (fun e => ODE.GAS (field e)) := by
  have h := Power.upper (D := Domain) (X := fun e => Line.field (field e)) (p := program)
    (fun e _ => name e) (fun _ he => zero he)
  simpa only [ls,las,gas] using h

theorem homogeneous_upper (d : ℕ) :
    Upper SigmaTwo (fun e => Domain e ∧ Homogeneous d (field e))
      (fun e => ODE.LS (field e)) := by
  have h := homogeneous_taylor_upper (d := d) (p := program)
    (D := fun e => Domain e ∧ Homogeneous d (field e)) (X := fun e => Line.field (field e))
    (fun e _ => name e) (fun _ h => zero h.1) (fun _ h => homogeneous h.2)
  simpa only [ls] using h

end Stability.Line.Polynomial
