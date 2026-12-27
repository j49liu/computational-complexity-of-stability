import Stability.Section07.ChartForward
import Stability.Section06.PeriodSegmentTube

/-! # The straight success section

A disk large enough to cover the square registers every point of the
section. Bounding its two horizontal offsets inside the routing domain
then rules out any other hits there. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Stability.Period.Routing.Chart.Segment (Site square)

structure Straight (P : Chart) {R η : ℝ} (s : Site P.N R η) where
  σ : ℝ
  positive : 0 < σ
  straight : ∀ x ∈ square η, s.embed x =
    ![P.success.center 0 + σ*x 0,P.success.center 1 + σ*x 1,P.success.center 2]
  radius : 2*(σ*(3*η/4))^2 < (P.success.h : ℝ)^2
  offsets : ∀ u ∈ P.N ∩ P.success.disk,
    |u 0 - P.success.center 0| < σ*(3*η/4) ∧ |u 1 - P.success.center 1| < σ*(3*η/4)

namespace Straight
variable {P : Chart} {R η : ℝ} {s : Site P.N R η} (h : Straight P s)

include h in
theorem entry : ∀ u ∈ P.N, P.hit u → ∃ x ∈ square η, u = s.embed x := by
  intro u hu hr
  have hd := P.success.ray_mem hr
  obtain ⟨h₀,h₁⟩ := h.offsets u ⟨hu,hd⟩
  let x : Period.Section.E :=
    ![(u 0 - P.success.center 0)/h.σ,(u 1 - P.success.center 1)/h.σ]
  have small {z : ℝ} (hz : |z| < h.σ*(3*η/4)) : ‖z/h.σ‖ < 3*η/4 := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos h.positive,div_lt_iff₀ h.positive,mul_comm]
    exact hz
  have hη : 0 < 3*η/4 := pos_of_mul_pos_right ((abs_nonneg _).trans_lt h₀) h.positive.le
  have hx : x ∈ square η := by
    apply mem_ball_zero_iff.mpr
    apply (pi_norm_lt_iff hη).mpr
    intro i
    fin_cases i
    · exact small h₀
    · exact small h₁
  refine ⟨x,hx,?_⟩
  rw [h.straight x hx]
  symm
  funext i
  fin_cases i
  · change P.success.center 0 + h.σ*((u 0-P.success.center 0)/h.σ) = u 0
    rw [mul_div_cancel₀ _ h.positive.ne',add_sub_cancel]
  · change P.success.center 1 + h.σ*((u 1-P.success.center 1)/h.σ) = u 1
    rw [mul_div_cancel₀ _ h.positive.ne',add_sub_cancel]
  · exact hd.2.symm

include h in
theorem hits : ∀ x ∈ square η, P.hit (s.embed x) := by
  intro x hx
  have hn : ‖x‖ < 3*η/4 := mem_ball_zero_iff.mp hx
  have hb (i : Fin 2) : (h.σ*x i)^2 ≤ (h.σ*(3*η/4))^2 := by
    have hi : |x i| ≤ 3*η/4 := (norm_le_pi_norm x i).trans hn.le
    rw [sq_le_sq,abs_mul,abs_of_pos h.positive,
      abs_of_pos (mul_pos h.positive ((norm_nonneg _).trans_lt hn))]
    exact mul_le_mul_of_nonneg_left hi h.positive.le
  rw [hit,P.success.ray,h.straight x hx]
  refine ⟨?_,rfl⟩
  simp [Period.Routing.Chart.Success.radiusSq]
  linarith [hb 0,hb 1,h.radius]

theorem wide : h.σ*η/3 ≤ P.success.h := by
  have hp : 0 < (P.success.h : ℝ) := by exact_mod_cast P.success.positive
  have hs : (h.σ*(3*η/4))^2 < (P.success.h : ℝ)^2 := by
    linarith [h.radius,sq_nonneg (h.σ*(3*η/4))]
  have hu := lt_of_abs_lt (abs_lt_of_sq_lt_sq hs hp.le)
  linarith

end Straight
end Stability.Radial.Lift.Chart
