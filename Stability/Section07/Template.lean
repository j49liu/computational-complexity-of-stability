import Stability.Section07.Parameter

/-! Compiling a fixed polynomial in the physical variables and a
rational parameter. A term consists of a physical multi-index, a
parameter exponent, and a rational vector. -/
noncomputable section
namespace Stability.Radial.Template
open Plane Pad Power Euler Scalar Numeric

variable {n : ℕ}

def qpow (q : QCode) (j : ℕ) := (mulQ q)^[j] (natQ 1)

theorem qpow_pr : Primrec₂ qpow :=
  Primrec.nat_iterate (h := fun z : QCode × ℕ => mulQ z.1) .snd (.const (natQ 1))
    ((mulQ_pr.comp (Primrec.fst.comp .fst) .snd).to₂)

@[simp] theorem qpow_val (q : QCode) (j : ℕ) : val (qpow q j) = val q ^ j := by
  induction j with
  | zero => simp [qpow]
  | succ j ih =>
    rw [show qpow q (j+1) = mulQ q (qpow q j) from Function.iterate_succ_apply' _ _ _,
      mul_val,ih,pow_succ,mul_comm]

def weighted (q : QCode) (v : VectorCode n) : VectorCode n :=
  (Encodable.encode (mulQ q (Net.unpack v.1).1,mulQ q (Net.unpack v.1).2),fun i => mulQ q (v.2 i))

theorem weighted_pr (n : ℕ) : Primrec₂ (weighted (n := n)) := by
  have hu := Net.unpack_pr.comp (Primrec.fst.comp (Primrec.snd
    (α := QCode) (β := VectorCode n)))
  exact ((Primrec.encode.comp ((mulQ_pr.comp .fst (Primrec.fst.comp hu)).pair
    (mulQ_pr.comp .fst (Primrec.snd.comp hu)))).pair
    (tuple_pr fun i => mulQ_pr.comp .fst
      (Primrec.fin_app.comp (Primrec.snd.comp .snd) (.const i)))).to₂

@[simp] theorem read_weighted (q : QCode) (v : VectorCode n) :
    Power.read (weighted q v) = val q • Power.read v := by
  ext i
  · fin_cases i <;> simp [Power.read,weighted,-Encodable.encode_prod_val]
  · simp [Power.read,weighted,-Encodable.encode_prod_val]

abbrev Table (n : ℕ) := List (Multi n × ℕ × VectorCode n)

def specialize (l : Table n) (q : QCode) : Poly.Table n :=
  l.map fun p => (p.1,weighted (qpow q p.2.1) p.2.2)

theorem specialize_pr (l : Table n) : Primrec (specialize l) :=
  Primrec.list_map (g := fun q (p : Multi n × ℕ × VectorCode n) =>
    (p.1,weighted (qpow q p.2.1) p.2.2)) (.const l)
    (((Primrec.fst.comp .snd).pair ((weighted_pr n).comp
      (qpow_pr.comp .fst (Primrec.fst.comp (Primrec.snd.comp .snd)))
      (Primrec.snd.comp (Primrec.snd.comp .snd)))).to₂)

def eval (l : Table n) (a : ℝ) (x : Space n) :=
  (l.map fun p => (monomial x p.1 * a ^ p.2.1) • Power.read p.2.2).sum

theorem evaluate (l : Table n) (q : QCode) : Poly.eval (specialize l q) = eval l (val q) := by
  funext x
  simp [Poly.eval,specialize,eval,Function.comp_def,mul_smul]

def program (m : ℕ) (l : Table n) (e : ℕ) := Poly.encode (specialize l (Parameter.code m e))

theorem program_pr (m : ℕ) (l : Table n) : Primrec (program m l) :=
  (Poly.encode_pr n).comp ((specialize_pr l).comp (Parameter.code_pr m))

theorem program_field (m : ℕ) (l : Table n) (e : ℕ) :
    Poly.field n (program m l e) = eval l (val (Parameter.code m e)) := by
  rw [Poly.field,program,Poly.decode_encode,evaluate]

end Stability.Radial.Template
