import Stability.Section11.QEDecision
import Stability.Section11.Endpoint

/-! Translate the sparse rational codes used for the Lie derivatives
into words and a conjunction of equations. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

open Endpoint

def point (m : ℕ) (ρ : Env) : Point m := fun i => ρ i.val

def repeatIndex (i n : ℕ) := (List.range n).map fun _ => i
def word {m : ℕ} (k : Fin m → ℕ) : List ℕ :=
  (Finset.univ : Finset (Fin m)).toList.flatMap fun i => repeatIndex i.val (k i)

def convertTerm {m : ℕ} (a : Code.Term m) : Term := (word a.1,a.2)
def convert {m : ℕ} (p : Code.Row m) : Row := p.map convertTerm
def equations {m : ℕ} (l : Code.Equations m) : DNF := [l.map fun p => (convert p,0)]

variable {m : ℕ} (ρ : Env)

theorem repeatIndex_spec (i n : ℕ) :
    ((repeatIndex i n).map ρ).prod = (ρ i)^n := by
  simp only [repeatIndex,List.map_map,Function.comp_def]
  change ((List.range n).map (Function.const ℕ (ρ i))).prod = _
  rw [List.map_const,List.length_range,List.prod_replicate]

theorem word_spec (k : Fin m → ℕ) :
    ((word k).map ρ).prod = ∏ i, point m ρ i ^ k i := by
  rw [word,List.map_flatMap,List.flatMap_def,List.prod_flatten,List.map_map]
  simp only [Function.comp_def,repeatIndex_spec]
  rw [← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rfl

theorem convertTerm_spec (a : Code.Term m) :
    mono ρ (convertTerm a) = MvPolynomial.aeval (point m ρ) (Code.term a) := by
  simp only [mono,convertTerm,word_spec,Code.term,MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [mul_comm]

theorem convert_spec (p : Code.Row m) :
    read ρ (convert p) = MvPolynomial.aeval (point m ρ) (Code.poly p) := by
  induction p with
  | nil => simp [convert,read_nil]
  | cons a p ih =>
    change read ρ (convertTerm a :: convert p) = _
    rw [read_cons,convertTerm_spec,ih,Code.cons,map_add]

@[simp] theorem equations_spec (l : Code.Equations m) :
    holds ρ (equations l) ↔ Code.Common l (point m ρ) := by
  simp only [equations,holds,List.mem_singleton,exists_eq_left,sat,List.forall_mem_map,
    convert_spec,sign_zero,Code.Common]

theorem repeatIndex_pr : Primrec₂ repeatIndex :=
  Primrec.list_map (g := fun z : ℕ × ℕ => fun _ => z.1) (Primrec.list_range.comp .snd)
    (Primrec.fst.comp .fst).to₂

theorem word_pr (m : ℕ) : Primrec (word (m := m)) :=
  Primrec.list_flatMap (g := fun (k : Fin m → ℕ) (i : Fin m) => repeatIndex i.val (k i))
    (.const Finset.univ.toList)
    (repeatIndex_pr.comp (Primrec.fin_val.comp .snd) (Primrec.fin_app.comp .fst .snd)).to₂

theorem convert_pr (m : ℕ) : Primrec (convert (m := m)) :=
  Primrec.list_map (g := fun _ => convertTerm (m := m)) .id
    (((word_pr m).comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂

theorem equations_pr (m : ℕ) : Primrec (equations (m := m)) :=
  Primrec.list_cons.comp (Primrec.list_map
    (g := fun (_ : Code.Equations m) p => (convert p,(0:ℤ))) .id
      (((convert_pr m).comp .snd).pair (.const 0)).to₂) (.const [])

end Stability.QE
