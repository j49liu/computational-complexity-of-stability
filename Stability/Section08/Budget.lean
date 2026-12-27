import Stability.Section08.Test

/-! # The two equations limiting radial growth

Scale the pair consisting of the initial first coordinate and an
exponential multiple of the second to its original radius. This gives
an entire solution for arbitrary continuous input. -/
noncomputable section
namespace Stability.Uniform
open Real Filter Topology MeasureTheory intervalIntegral

theorem budget_exists {α : ℝ} {A : ℝ → ℝ} (hA : Continuous A) (ξ₀ η₀ : ℝ) :
    ∃ ξ η : ℝ → ℝ, ξ 0 = ξ₀ ∧ η 0 = η₀ ∧
      (∀ t, HasDerivAt ξ (-α * A t * ξ t * η t ^ 2) t) ∧
      (∀ t, HasDerivAt η (α * A t * η t * ξ t ^ 2) t) ∧
      (∀ t, ξ t ^ 2 + η t ^ 2 = ξ₀ ^ 2 + η₀ ^ 2) ∧
      (0 < α → η₀ ≠ 0 → Tendsto (fun t => ∫ s in (0:ℝ)..t, A s) atTop atTop →
        Tendsto (fun t => ξ t ^ 2) atTop (𝓝 0)) := by
  by_cases hη : η₀ = 0
  · subst η₀
    refine ⟨fun _ => ξ₀, fun _ => 0, rfl, rfl, fun t => ?_, fun t => ?_,
      fun _ => rfl, fun _ h => (h rfl).elim⟩
    · simpa using hasDerivAt_const t ξ₀
    · simpa using hasDerivAt_const t (0:ℝ)
  let B := ξ₀ ^ 2 + η₀ ^ 2
  have hb : 0 < B := by unfold B; positivity
  let I (t : ℝ) := ∫ s in (0:ℝ)..t, A s
  let Y (t : ℝ) := η₀ * exp (B * α * I t)
  let R (t : ℝ) := ξ₀ ^ 2 + Y t ^ 2
  let a (t : ℝ) := (√(R t / B))⁻¹
  have hY₀ : Y 0 = η₀ := by simp [Y, I]
  have hY (t : ℝ) : HasDerivAt Y (B * α * A t * Y t) t := by
    have hi : HasDerivAt I (A t) t :=
      integral_hasDerivAt_right (hA.intervalIntegrable 0 t)
        (hA.stronglyMeasurableAtFilter _ _) hA.continuousAt
    apply (((hi.const_mul (B * α)).exp).const_mul η₀).congr_deriv
    unfold Y
    ring
  have hr (t : ℝ) : 0 < R t := by unfold R Y; positivity
  have hr₀ : R 0 = B := by rw [show R 0 = ξ₀ ^ 2 + Y 0 ^ 2 from rfl, hY₀]
  have ha₀ : a 0 = 1 := by simp [a, hr₀, hb.ne']
  have hn (t : ℝ) : a t ^ 2 * R t = B := by
    rw [show a t = (√(R t / B))⁻¹ from rfl, inv_pow, sq_sqrt (div_pos (hr t) hb).le,
      inv_div, div_mul_cancel₀ _ (hr t).ne']
  have ha (t : ℝ) : HasDerivAt a (-(a t)^3 * (α * A t * Y t ^ 2)) t := by
    have hd : HasDerivAt R (2 * B * (α * A t * Y t ^ 2)) t := by
      apply (((hY t).fun_pow 2).const_add (ξ₀ ^ 2)).congr_deriv
      norm_num
      ring
    have hq := div_pos (hr t) hb
    apply ((((hd.div_const B).sqrt hq.ne').fun_inv (sqrt_pos.mpr hq).ne')).congr_deriv
    unfold a
    field_simp
  refine ⟨fun t => a t * ξ₀, fun t => a t * Y t, by simp [ha₀], by simp [ha₀, hY₀],
    fun t => ?_, fun t => ?_, fun t => ?_, fun hα _ hi => ?_⟩
  · apply ((ha t).mul_const ξ₀).congr_deriv
    ring
  · apply ((ha t).fun_mul (hY t)).congr_deriv
    rw [← hn t]
    unfold R
    ring
  · simpa only [R, mul_pow, mul_add] using hn t
  · have he : Tendsto (fun t => exp (B * α * I t)) atTop atTop :=
      tendsto_exp_atTop.comp (hi.const_mul_atTop (mul_pos hb hα))
    have hy : Tendsto (fun t => Y t ^ 2) atTop atTop := by
      simp only [Y, mul_pow]
      exact ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp he).const_mul_atTop
        (sq_pos_of_ne_zero hη)
    have hR : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ (ξ₀ ^ 2) hy
    have hq (t : ℝ) : (a t * ξ₀)^2 = (B * ξ₀^2) / R t := by
      rw [eq_div_iff (hr t).ne', ← hn t]
      ring
    simp_rw [hq]
    exact tendsto_const_nhds.div_atTop hR

end Stability.Uniform
