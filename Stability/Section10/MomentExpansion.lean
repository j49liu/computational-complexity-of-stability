import Stability.Section10.MomentTable

/-! Linear substitution respects addition, including cancellation
of repeated or out-of-range monomials. -/
noncomputable section
namespace Stability.Moments.Polynomial.Raw

open MvPolynomial

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem linear_add (D : ℕ) (p q : Poly ι) :
    linear D (p+q) = linear D p + linear D q := by
  have h (a : ι →₀ ℕ) : (p+q).coeff a = p.coeff a + q.coeff a :=
    (MvPolynomial.coeffAddMonoidHom a).map_add p q
  simp only [linear_table_unrestricted,h,map_add,add_mul,Finset.sum_add_distrib]

omit [Fintype ι] in
theorem linear_zero (D : ℕ) : linear D (0 : Poly ι) = 0 := by
  simp [linear]

theorem linear_scale (D : ℕ) (a : ℚ) (p : Poly ι) :
    linear D (C a * p) = C a * linear D p := by
  simp only [linear_table_unrestricted,coeff_C_mul,map_mul,Finset.mul_sum,mul_assoc]

omit [Fintype ι] in
theorem linear_term (D : ℕ) (m : Multiset ι) :
    linear D (MvPolynomial.monomial (Multiset.toFinsupp m) 1 : Poly ι) = variableOf D m := by
  simp [linear,support_monomial,coeff_monomial]

end Stability.Moments.Polynomial.Raw
