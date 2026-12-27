import Stability.Section11.QESamples

/-! Select one variable, count its occurrences in each word and
retain the other letters as polynomial parameters. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Polynomial

def countStep (j i : ℕ) (r : ℕ × List ℕ) :=
  if i = j then (r.1+1,r.2) else (r.1,i::r.2)

def divide (j : ℕ) (l : List ℕ) := l.foldr (countStep j) (0,[])
def separate (j : ℕ) (m : Term) : Part :=
  let r := divide j m.1
  (r.1,[(r.2,m.2)])
def line (j : ℕ) (p : Row) : Line := p.map (separate j)
def specialize (j : ℕ) (g : Clause) : Line.Pattern := g.map fun a => (line j a.1,a.2)

variable (ρ : Env) (j : ℕ) (x : ℝ)

theorem divide_spec (l : List ℕ) :
    (l.map (Function.update ρ j x)).prod =
      ((divide j l).2.map ρ).prod * x ^ (divide j l).1 := by
  induction l with
  | nil => simp [divide]
  | cons i l ih =>
    have h : divide j (i::l) = countStep j i (divide j l) := rfl
    rw [h,List.map_cons,List.prod_cons,ih]
    by_cases he : i = j
    · simp [he,countStep,pow_succ]
      ring
    · simp [he,countStep,mul_assoc]

theorem separate_spec (m : Term) :
    (Line.part ρ (separate j m)).eval x = mono (Function.update ρ j x) m := by
  simp only [Line.part,separate,eval_mul,eval_C,eval_pow,eval_X,read_cons,read_nil,add_zero,mono,
    divide_spec ρ j x]
  ring

theorem line_spec (p : Row) :
    (Line.poly ρ (line j p)).eval x = read (Function.update ρ j x) p := by
  induction p with
  | nil => simp [line,read_nil]
  | cons m p ih =>
    change (Line.poly ρ (separate j m :: line j p)).eval x = _
    rw [Line.poly_cons,eval_add,separate_spec,ih,read_cons]

theorem specialize_spec (g : Clause) :
    Line.matchesAt ρ (specialize j g) x ↔ sat (Function.update ρ j x) g := by
  simp only [Line.matchesAt,specialize,List.forall_mem_map,line_spec,sat]

theorem divide_pr : Primrec₂ divide := by
  refine Primrec.list_foldr (h := fun (z : ℕ × List ℕ) (t : ℕ × ℕ × List ℕ) =>
    countStep z.1 t.1 t.2) .snd (.const _) ?_
  have ht := Primrec.snd (α := ℕ × List ℕ) (β := ℕ × ℕ × List ℕ)
  have hi := Primrec.fst.comp ht
  have hn := Primrec.fst.comp (Primrec.snd.comp ht)
  have hl := Primrec.snd.comp (Primrec.snd.comp ht)
  exact (Primrec.ite (Primrec.eq.comp hi (Primrec.fst.comp .fst))
    ((Primrec.succ.comp hn).pair hl) (hn.pair (Primrec.list_cons.comp hi hl))).to₂

theorem separate_pr : Primrec₂ separate := by
  have h := divide_pr.comp (Primrec.fst (α := ℕ) (β := Term)) (Primrec.fst.comp .snd)
  exact ((Primrec.fst.comp h).pair (Primrec.list_cons.comp
    ((Primrec.snd.comp h).pair (Primrec.snd.comp .snd)) (.const []))).to₂

theorem line_pr : Primrec₂ line :=
  Primrec.list_map (g := fun z : ℕ × Row => separate z.1) .snd
    (separate_pr.comp (Primrec.fst.comp .fst) .snd).to₂

theorem specialize_pr : Primrec₂ specialize :=
  Primrec.list_map (g := fun (z : ℕ × Clause) (a : Atom) => (line z.1 a.1,a.2)) .snd
    ((line_pr.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
      (Primrec.snd.comp .snd)).to₂

end Stability.QE
