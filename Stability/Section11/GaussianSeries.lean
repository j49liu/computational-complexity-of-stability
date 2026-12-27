import Stability.Section11.GaussianIndex
import Stability.Section11.Damping

/-! # Gaussian series over all real coordinates

The same product of exponential series computes the value at a real
point and the absolute majorant on a complex polydisk. Absolute
summability justifies the product indexing. -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power Scalar Numeric Finset
variable {n d : ℕ}

private theorem hasSum_mul {α β : Type} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun t : α × β => f t.1 * g t.2) (a*b) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

theorem product_series (x : Fin d → ℝ) :
    HasSum (fun j : Fin d → ℕ => ∏ i, (x i)^(j i)/(j i).factorial)
      (Real.exp (∑ i, x i)) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Fin.sum_univ_succ,Real.exp_add]
    apply (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff.mp
    have h₁ := ExpList.series (x 0)
    have h₂ := ih (fun i => x i.succ)
    apply (hasSum_mul h₁ h₂).congr_fun
    intro j
    simp [Fin.prod_univ_succ,Fin.consEquiv,mul_div_mul_comm]

theorem term_sum (p : Multi n × VectorCode n) (x : Space n) :
    HasSum (fun k => monomial x k • Power.read (term p k))
      (Damping.weight x • (monomial x p.1 • Power.read p.2)) := by
  have he := product_series (fun i => -((sep n).symm x i)^2)
  rw [sum_neg_distrib] at he
  apply ((shift_inj p.1).hasSum_iff _).mp
  · apply (he.smul_const (monomial x p.1 • Power.read p.2)).congr_fun
    intro j
    simp only [Function.comp_apply,shifted,smul_smul,monomial_shift,multiplier_val]
    congr 1
    rw [mul_assoc,← prod_mul_distrib,mul_comm (monomial x p.1)]
    congr 1
    apply prod_congr rfl
    intro i _
    rw [neg_eq_neg_one_mul,mul_pow,pow_mul]
    ring
  intro k hk
  simp [other p hk]

theorem multiplier_norm (j : Fin d → ℕ) :
    ‖Numeric.val (multiplier j)‖ = ∏ i, (↑(j i).factorial:ℝ)⁻¹ := by
  rw [multiplier_val,norm_prod]
  apply prod_congr rfl
  intro i _
  simp

theorem term_norm (p : Multi n × VectorCode n) (R : ℕ) :
    HasSum (fun k => (R:ℝ)^degree k * ‖Power.read (term p k)‖)
      ((R:ℝ)^degree p.1 * ‖Power.read p.2‖ * Real.exp (↑(n+2) * (R:ℝ)^2)) := by
  have he := product_series (fun _ : Fin (n+2) => (R:ℝ)^2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  apply ((shift_inj p.1).hasSum_iff _).mp
  · apply (he.mul_left ((R:ℝ)^degree p.1 * ‖Power.read p.2‖)).congr_fun
    intro j
    simp only [Function.comp_apply,shifted,degree_shift,norm_smul,multiplier_norm]
    rw [pow_add,← prod_pow_eq_pow_sum]
    simp_rw [div_eq_mul_inv,← pow_mul,prod_mul_distrib]
    ring
  intro k hk
  simp [other p hk]

theorem represents (l : Poly.Table n) (x : Space n) :
    HasSum (fun k => monomial x k • Power.read (coeff l k))
      (Damping.damp (Poly.eval l) x) := by
  induction l with
  | nil => simp [coeff,Damping.damp,Poly.eval]
  | cons p l ih =>
    simpa only [Damping.damp,Poly.eval,List.map_cons,List.sum_cons,coeff,List.foldr_cons,
      Poly.read_plus,smul_add] using (term_sum p x).add ih

end Stability.Gaussian
