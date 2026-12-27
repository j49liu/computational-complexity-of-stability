import Stability.Section08.Tube
import Stability.Section08.Terminal

/-! # Comparison with a reference trajectory on the last interval -/
noncomputable section
namespace Stability.Uniform
open Set Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {A D : E → E} {W R : E → ℝ} {u : ℝ → E} {a b T : ℝ}

namespace Tube
variable (H : Tube S Z A D W R)
open intervalIntegral

private theorem root_bound {s : ℝ} (h : W (u s) ≤ H.η * exp (-2*H.r*(s-a))) :
    √(W (u s)) ≤ √H.η * exp (-H.r*(s-a)) := by
  have he := Real.sqrt_le_sqrt h
  rw [show -2*H.r*(s-a) = -H.r*(s-a) + -H.r*(s-a) by ring,exp_add,
    sqrt_mul H.depth.le,← pow_two,sqrt_sq (exp_pos _).le] at he
  exact he

theorem shadow (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, u t ∈ S)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (A (u t)) t)
    (hw : ∀ t ∈ Icc a b, W (u t) ≤ H.η * exp (-2*H.r*(t-a))) :
    ∃ v : ℝ → E, ContinuousOn v (Icc a b) ∧ (∫ s in a..b, R (v s)) ≤ H.M ∧
      ∀ s ∈ Icc a b, R (u s) ≤ R (v s) + H.K * H.error * exp (-H.r*(s-a)) := by
  have hh (t : ℝ) (ht : t ∈ Icc a b) : W (u t) ≤ H.η := by
    have he : exp (-2*H.r*(t-a)) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [H.pos])
        (sub_nonneg.mpr ht.1))
    exact (hw t ht).trans (mul_le_of_le_one_right H.depth.le he)
  have hb := right_mem_Icc.mpr hab
  obtain ⟨p,hp,hbp⟩ := H.near _ (hs b hb) (hh b hb)
  obtain ⟨v,hv,hv',hm⟩ := H.reference p hp a b hab
  have hC := mul_nonneg H.cost (sqrt_nonneg H.η)

  have he (s : ℝ) (ht : s ∈ Icc a b) :
      ‖deriv u s - deriv v s‖ ≤ H.L * ‖u s - v s‖ +
        H.C * √H.η * exp (-H.r*(s-a)) := by
    rw [(hu s ht).deriv,(hv' s ht).2.deriv, mul_assoc H.C]
    exact (H.compare _ (hs s ht) (hh s ht) _ (hv' s ht).1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (H.root_bound (hw s ht)) H.cost) _)
  have hterm : ‖u b - v b‖ ≤ H.C * √H.η * exp (-H.r*(b-a)) := by
    rw [hv,mul_assoc]
    exact hbp.trans (mul_le_mul_of_nonneg_left (H.root_bound (hw b hb)) H.cost)
  have hd := terminal_estimate hab H.lip H.gap hC
    (fun t ht => (hu t ht).differentiableAt) (fun t ht => (hv' t ht).2.differentiableAt)
    he hterm
  refine ⟨v,fun t ht => (hv' t ht).2.continuousAt.continuousWithinAt,hm,fun s ht => ?_⟩
  rw [mul_assoc H.K]
  exact (H.reward _ (hs s ht) (hh s ht) _ (hv' s ht).1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hd s ht) H.slope) _)

end Tube
end Stability.Uniform
