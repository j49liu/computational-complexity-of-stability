import Stability.Section08.Clock

/-! # Finite comparison near an invariant subset of an angular field

The comparison flow is used backwards from a point near the final
direction. This keeps the Lipschitz constant of the damping term
out of the comparison exponent. -/
noncomputable section
namespace Stability.Uniform
open Set Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {A D : E → E} {W R : E → ℝ} {u : ℝ → E} {a b T : ℝ}

structure Tube (S Z : Set E) (A D : E → E) (W R : E → ℝ) where
  η : ℝ
  r : ℝ
  L : ℝ
  C : ℝ
  K : ℝ
  M : ℝ
  depth : 0 < η
  lip : 0 ≤ L
  gap : L < r
  cost : 0 ≤ C
  slope : 0 ≤ K
  bound : 0 ≤ M
  smooth : Differentiable ℝ W
  cont : Continuous R
  outside : ∀ x ∈ S, η ≤ W x → R x ≤ 0
  decrease : ∀ x ∈ S, W x ≤ η → fderiv ℝ W x (A x) ≤ -2*r*W x
  near : ∀ x ∈ S, W x ≤ η → ∃ p ∈ Z, ‖x - p‖ ≤ C * √(W x)
  compare : ∀ x ∈ S, W x ≤ η → ∀ p ∈ Z, ‖A x - D p‖ ≤ L * ‖x - p‖ + C * √(W x)
  reward : ∀ x ∈ S, W x ≤ η → ∀ p ∈ Z, R x ≤ R p + K * ‖x - p‖
  reference : ∀ p ∈ Z, ∀ a b : ℝ, a ≤ b → ∃ v : ℝ → E, v b = p ∧
    (∀ t ∈ Icc a b, v t ∈ Z ∧ HasDerivAt v (D (v t)) t) ∧
    (∫ s in a..b, R (v s)) ≤ M

namespace Tube
variable (H : Tube S Z A D W R)

def error := H.C * √H.η + H.C * √H.η / (H.r-H.L)

theorem pos : 0 < H.r := H.lip.trans_lt H.gap

theorem error_nonneg : 0 ≤ H.error := by
  have := H.cost
  have := sub_pos.mpr H.gap
  unfold error
  positivity

theorem integral_exp_bound (a b : ℝ) :
    (∫ s in a..b, exp (-H.r*(s-a))) ≤ 1/H.r := by
  have hp := H.pos
  have hd (s : ℝ) : HasDerivAt (fun t => -exp (-H.r*(t-a))/H.r)
      (exp (-H.r*(s-a))) s := by
    convert ((((hasDerivAt_id' s).sub_const a).const_mul (-H.r)).exp.neg.div_const H.r) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun s => exp (-H.r*(s-a))) by fun_prop).intervalIntegrable _ _)]
  rw [sub_self,mul_zero,exp_zero,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [exp_pos (-H.r*(b-a))]) hp.le

end Tube
end Stability.Uniform
