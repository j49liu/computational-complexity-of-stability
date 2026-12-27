import Stability.Section11.QEZeros
import Stability.Section02.LinePolynomial

/-! # Proposition 11.2

At the Euclidean growth bound one, both attraction tests on sparse
polynomial lists have total computable extensions in every dimension. -/

noncomputable section
namespace Stability.Endpoint
open Plane Pad Power

theorem decision (n : ℕ) :
    Upper ComputablePred (Promise n) (fun e => ODE.LAS (Poly.field n e)) ∧
    Upper ComputablePred (Promise n) (fun e => ODE.GAS (Poly.field n e)) :=
  decision_of_rcf n (QE.alone_decidable _).computablePred (QE.only_decidable _).computablePred

/-- Uniform over the input lists for each dimension, including dimension one.
Any linearly isometric realization of the stored field can be used. -/
theorem list_decision (m : ℕ) :
    ∃ L G : Code.Field m → Prop, ComputablePred L ∧ ComputablePred G ∧
      ∀ (B : Code.Field m) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [ProperSpace E] {F : E → E} {u : E ≃ₗᵢ[ℝ] Point m},
        Realizes F u (Code.system B) → Bound F (fun x => ∑ i, u x i ^ 2) →
        (L B ↔ ODE.LAS F) ∧ (G B ↔ ODE.GAS F) := by
  obtain ⟨f,hf,h⟩ := Code.transform m
  refine ⟨fun B => Code.Alone (f B),fun B => Code.Only (f B),?_,?_,?_⟩
  · obtain ⟨g,hg,he⟩ := ComputablePred.computable_iff.mp (QE.alone_decidable m).computablePred
    exact ComputablePred.computable_iff.mpr ⟨_,hg.comp hf,by rw [he]⟩
  · obtain ⟨g,hg,he⟩ := ComputablePred.computable_iff.mp (QE.only_decidable m).computablePred
    exact ComputablePred.computable_iff.mpr ⟨_,hg.comp hf,by rw [he]⟩
  intro B E _ _ _ F u hr hb
  exact ⟨(h B hr hb).1.symm,(h B hr hb).2.symm⟩

namespace ScalarInput
open Scalar.Numeric Stability.Line.Polynomial

def isometry : ℝ ≃ₗᵢ[ℝ] Point 1 where
  toLinearEquiv := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  norm_map' := fun x => pi_norm_const x

def scalarRow (l : Table) : Code.Row 1 := l.map fun a => (fun _ => a.1,a.2)
def fieldCode (e : ℕ) : Code.Field 1 := fun _ => scalarRow (decode e)
def Accepted (e : ℕ) := Bound (field e) (fun x => x^2)

theorem fieldCode_pr : Primrec fieldCode := by
  have hd : Primrec decode := Primrec.option_getD.comp .decode (.const _)
  exact tuple_pr fun _ => Primrec.list_map
    (g := fun (_ : ℕ) (a : ℕ × QCode) => (fun _ : Fin 1 => a.1,a.2)) hd
    ((tuple_pr (fun _ => Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂

theorem realizes_code (e : ℕ) : Realizes (field e) isometry (Code.system (fieldCode e)) := by
  intro x i
  change eval (decode e) x = MvPolynomial.aeval (isometry x) (Code.poly (scalarRow (decode e)))
  generalize decode e = l
  induction l with
  | nil => simp [eval,scalarRow]
  | cons a l ih =>
    change x^a.1 * val a.2 + eval l x =
      MvPolynomial.aeval _ (Code.poly (((fun _ => a.1),a.2)::scalarRow l))
    rw [Code.cons,map_add,ih,Code.term,MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fintype.prod_unique]
    have hu (j : Fin 1) : isometry x j = x := rfl
    simp [hu,mul_comm]

theorem scalar :
    Upper ComputablePred Accepted (fun e => ODE.LAS (field e)) ∧
    Upper ComputablePred Accepted (fun e => ODE.GAS (field e)) := by
  obtain ⟨L,G,hL,hG,h⟩ := list_decision 1
  have hs (e : ℕ) (he : Accepted e) : Bound (field e) (fun x => ∑ i, isometry x i ^ 2) := by
    simp only [Fintype.sum_unique]
    exact he
  refine ⟨⟨fun e => L (fieldCode e),?_,fun e he => (h _ (realizes_code e) (hs e he)).1⟩,
    ⟨fun e => G (fieldCode e),?_,fun e he => (h _ (realizes_code e) (hs e he)).2⟩⟩
  · obtain ⟨g,hg,he⟩ := ComputablePred.computable_iff.mp hL
    exact ComputablePred.computable_iff.mpr ⟨_,hg.comp fieldCode_pr.to_comp,by rw [he]⟩
  obtain ⟨g,hg,he⟩ := ComputablePred.computable_iff.mp hG
  exact ComputablePred.computable_iff.mpr ⟨_,hg.comp fieldCode_pr.to_comp,by rw [he]⟩

end ScalarInput
end Stability.Endpoint
