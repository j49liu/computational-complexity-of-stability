import Stability.Section11.EndpointTables

/-! # Printing a polynomial family with a natural parameter

The variable none denotes the parameter. Substitution replaces that
variable by a single constant row. Multiplication and addition of rows
then give a primitive recursive code for each coordinate. -/
noncomputable section
namespace Stability.Uniform
open Plane Pad Power Scalar Numeric Stability.Endpoint.Code MvPolynomial

variable {n : ℕ}

private theorem print_var (j : Option (Fin n)) :
    ∃ g : ℕ → Row n, Primrec g ∧ ∀ e (x : Fin n → ℝ),
      aeval x (poly (g e)) = Option.elim j (e : ℝ) x := by
  cases j with
  | none =>
    refine ⟨fun e => [(0,natQ e)],
      Primrec.list_cons.comp ((Primrec.const _).pair natQ_pr) (.const []),fun e x => ?_⟩
    have h₀ : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
    simp [Endpoint.Code.term,h₀,Endpoint.Code.rat,natQ]
  | some j =>
    obtain ⟨l,hl⟩ := onto (X j)
    exact ⟨fun _ => l,.const _,fun _ x => by rw [hl,aeval_X]; rfl⟩

theorem print_row (p : MvPolynomial (Option (Fin n)) ℚ) :
    ∃ g : ℕ → Row n, Primrec g ∧ ∀ e (x : Fin n → ℝ),
      aeval x (poly (g e)) = aeval (fun a => Option.elim a (e : ℝ) x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨l,hl⟩ := onto (C c : MvPolynomial (Fin n) ℚ)
    exact ⟨fun _ => l,.const _,fun e x => by rw [hl,aeval_C,aeval_C]⟩
  | add p q hp hq =>
    obtain ⟨a,ha,ea⟩ := hp
    obtain ⟨b,hb,eb⟩ := hq
    refine ⟨fun e => a e ++ b e,Primrec.list_append.comp ha hb,fun e x => ?_⟩
    rw [append,map_add,ea,eb,map_add]
  | mul_X p j hp =>
    obtain ⟨a,ha,ea⟩ := hp
    obtain ⟨b,hb,eb⟩ := print_var j
    refine ⟨fun e => times (a e) (b e),(times_pr n).comp ha hb,fun e x => ?_⟩
    rw [times_spec,map_mul,ea,eb,map_mul,aeval_X]

theorem print_family (p : Fin (n+2) → MvPolynomial (Option (Fin (n+2))) ℚ) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e (x : Fin (n+2) → ℝ) i,
      ((sep n).symm (Poly.field n (g e) (sep n x))) i =
        aeval (fun a => Option.elim a (e : ℝ) x) (p i) := by
  choose r hr he using fun i => print_row (p i)
  let l (e : ℕ) : Endpoint.Code.Field (n+2) := fun i => r i e
  have hl : Primrec l := tuple_pr hr
  refine ⟨fun e => Poly.encode (toTable (l e)),(Poly.encode_pr n).comp
    ((toTable_pr n).comp hl),fun e x i => ?_⟩
  rw [realizes_encoded (l e),LinearIsometryEquiv.symm_apply_apply]
  exact he i e x

end Stability.Uniform

