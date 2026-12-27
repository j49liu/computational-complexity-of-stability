import Stability.Section10.MomentEffective
import Stability.Section10.MomentTable

/-! # A primitive-recursive compiler for each input size and degree

All renamings are between fixed finite sets. A primitive-recursive
row operation reads coefficients, counting duplicate monomials. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Pad Power Euler Scalar Numeric
open Stability.Endpoint.Code MvPolynomial
variable {n m D : ℕ}

variable (e : Coord (Fin n) D ≃ Fin m)

theorem linear_printer (i : Fin n) :
    Prints (fun f : Endpoint.Code.Field n => rename e (linear D (system f i))) := by
  simp only [linear_table_unrestricted,map_sum,map_mul,rename_C]
  apply Prints.sum Finset.univ (fun (a : Bounded (Fin n) D) f =>
    C ((system f i).coeff (Multiset.toFinsupp a.index)) * rename e (variableOf D a.index))
  exact fun _ => (Prints.coefficient _ _).mul (Prints.fixed _)

theorem row_printer (j : Coord (Fin n) D) :
    Prints (fun f : Endpoint.Code.Field n => rename e (compile D (system f) j)) := by
  simp only [compile,map_sum,map_mul,map_add,rename_C,sub_eq_add_neg]
  apply Prints.add _ (Prints.fixed _)
  apply Prints.sum Finset.univ (fun i f => C (j.val.index.count i : ℚ) *
    (rename e (linear D (system f i)) + rename e (variableOf D {i})) *
      rename e (variableOf D (j.val.index.erase i)))
  intro i
  exact ((Prints.fixed _).mul ((linear_printer e i).add (Prints.fixed _))).mul (Prints.fixed _)

theorem primitive_rows :
    ∃ g : Endpoint.Code.Field n → Endpoint.Code.Field m, Primrec g ∧
      ∀ f j, system (g f) (e j) = rename e (compile D (system f) j) := by
  choose row hp hs using (fun j => row_printer e j)
  refine ⟨fun f i => row (e.symm i) f,tuple_pr (fun i => hp _),fun f j => ?_⟩
  simp only [system,Equiv.symm_apply_apply]
  exact hs j f

end Stability.Moments.Polynomial
