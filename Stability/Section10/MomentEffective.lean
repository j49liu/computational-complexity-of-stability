import Stability.Section11.EndpointSearch
import Stability.Section10.RationalLift

/-! # Primitive recursion on the rational rows of the lift -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Pad Power Euler Scalar Numeric
open Stability.Endpoint.Code MvPolynomial
variable {n m D : ℕ}

def Prints (p : Field n → Poly (Fin m)) :=
  ∃ g : Field n → Row m, Primrec g ∧ ∀ f, poly (g f) = p f

variable {p q : Field n → Poly (Fin m)}

theorem Prints.fixed (P : Poly (Fin m)) : Prints (n := n) (fun _ => P) := by
  obtain ⟨l,hl⟩ := onto P
  exact ⟨fun _ => l,.const _,fun _ => hl⟩

theorem Prints.coefficient (i : Fin n) (α : Fin n →₀ ℕ) :
    Prints (fun f : Field n => (C ((system f i).coeff α) : Poly (Fin m))) := by
  let d := Finsupp.equivFunOnFinite α
  refine ⟨fun f => [(0,atDegree (f i) d)],Primrec.list_cons.comp (Primrec.pair (.const _)
    ((atDegree_pr n).comp (Primrec.fin_app.comp .id (.const i)) (.const d))) (.const []),?_⟩
  intro f
  have h := coeff_spec (f i) d
  rw [show Finsupp.equivFunOnFinite.symm d = α from Equiv.symm_apply_apply _ _] at h
  have h₀ : Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 := by ext; rfl
  simp [system,h,Endpoint.Code.term,h₀]

theorem Prints.add (hp : Prints p) (hq : Prints q) : Prints fun f => p f + q f := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  exact ⟨fun f => a f ++ b f,Primrec.list_append.comp ha hb,fun f => by rw [append,ea,eb]⟩

theorem Prints.mul (hp : Prints p) (hq : Prints q) : Prints fun f => p f * q f := by
  obtain ⟨a,ha,ea⟩ := hp
  obtain ⟨b,hb,eb⟩ := hq
  exact ⟨fun f => times (a f) (b f),(times_pr m).comp ha hb,fun f => by rw [times_spec,ea,eb]⟩

theorem Prints.sum {I : Type} (s : Finset I) (a : I → Field n → Poly (Fin m))
    (h : ∀ i, Prints (a i)) : Prints fun f => ∑ i ∈ s, a i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Prints.fixed (n := n) (0 : Poly (Fin m)))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Stability.Moments.Polynomial
