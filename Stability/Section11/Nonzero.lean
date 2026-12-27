import Stability.Section02.Polynomial

/-! # Uniqueness of the coefficients of a sparse polynomial field

The list representation allows repeated exponents. Evaluating one output
coordinate at a time turns the list into a multivariate polynomial over
the reals. Its formal coefficients recover the accumulated list entries. -/
noncomputable section
namespace Stability.Poly
open Plane Pad Power
variable {n : ℕ}

private def exponents (k : Multi n) : Fin (n+2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (vec k.1.1 k.1.2 k.2)

private theorem exponents_inj : Function.Injective (exponents (n := n)) := by
  intro k j h
  have he : vec k.1.1 k.1.2 k.2 = vec j.1.1 j.1.2 j.2 :=
    Finsupp.equivFunOnFinite.symm.injective h
  refine Prod.ext (Prod.ext (congrFun he 0) (congrFun he 1)) ?_
  funext i
  simpa [vec] using congrFun he i.succ.succ

private def entry (l : Table n) (i : Fin (n+2)) : MvPolynomial (Fin (n+2)) ℝ :=
  (l.map fun p => MvPolynomial.monomial (exponents p.1)
    ((sep n).symm (Power.read p.2) i)).sum

private theorem entry_coeff (l : Table n) (i : Fin (n+2)) (k : Multi n) :
    (entry l i).coeff (exponents k) =
      (sep n).symm (Power.read (coeff l k)) i := by
  induction l with
  | nil => simp [entry,coeff]
  | cons p l ih =>
    simp only [entry,List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      MvPolynomial.coeff_monomial,exponents_inj.eq_iff] at ih ⊢
    by_cases h : p.1 = k <;> simp [coeff,h,ih]

private theorem entry_value (l : Table n) (i : Fin (n+2)) (x : Fin (n+2) → ℝ) :
    MvPolynomial.eval x (entry l i) =
      (sep n).symm (eval l (sep n x)) i := by
  induction l with
  | nil => simp [entry,eval]
  | cons p l ih =>
    simp only [entry,eval,List.map_cons,List.sum_cons,map_add,Pi.add_apply,
      map_smul,Pi.smul_apply,smul_eq_mul] at ih ⊢
    rw [ih,MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_succ,Fin.prod_univ_succ]
    apply congrArg (· + _)
    rw [mul_comm]
    apply congrArg (· * _)
    change (x 0 ^ p.1.1.1) * (x 1 ^ p.1.1.2 *
      ∏ j : Fin n, x j.succ.succ ^ exponents p.1 j.succ.succ) =
      (x 0 ^ p.1.1.1 * x 1 ^ p.1.1.2) * ∏ j : Fin n, x j.succ.succ ^ p.1.2 j
    simp [exponents,vec,mul_assoc]

theorem coeff_of_eval_eq {l m : Table n} (h : eval l = eval m) (k : Multi n) :
    Power.read (coeff l k) = Power.read (coeff m k) := by
  apply (sep n).symm.injective
  funext i
  have he : entry l i = entry m i := by
    apply MvPolynomial.funext
    intro x
    rw [entry_value,entry_value,h]
  rw [← entry_coeff,← entry_coeff,he]

theorem nonzero {n d e : ℕ} (h : Domain n d e) : field n e ≠ 0 := by
  intro hz
  obtain ⟨k,_,hk⟩ := h.2.2
  have he : eval (decode n e) = eval [] := hz
  exact hk (by simpa [coeff] using coeff_of_eval_eq he k)

end Stability.Poly
