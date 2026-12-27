import Stability.Section09.SelectPrimitive

/-! # Real tests for the complex average of the selector -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

def MeanZero (f : ℝ → ℝ) : Prop :=
  Tendsto (fun T : ℝ => T⁻¹ * ∫ s in (0:ℝ)..T, f s) atTop (𝓝 0)

theorem complex_limit {z : ℝ → ℂ} (hc : Continuous z)
    (hr : MeanZero fun s => (z s).re) (hi : MeanZero fun s => (z s).im) :
    Tendsto (cesaroMeanAt z) atTop (𝓝 0) := by
  have h₁ := (continuous_ofReal.tendsto _).comp (show Tendsto _ _ _ from hr)
  have h₂ := (continuous_ofReal.tendsto _).comp (show Tendsto _ _ _ from hi)
  have h := h₁.add (h₂.mul_const I)
  rw [ofReal_zero,zero_mul,zero_add] at h
  apply h.congr
  intro T
  let f := fun t => ((z t).re : ℂ)
  let g := fun t => (z t).im * I
  have he : z = (fun t => f t + g t) := funext fun t => (re_add_im _).symm
  simp only [Function.comp_apply,ofReal_mul,ofReal_inv]
  unfold cesaroMeanAt
  conv_rhs => rw [he, intervalIntegral.integral_add
    ((show Continuous f from by unfold f; fun_prop).intervalIntegrable _ _)
    ((show Continuous g from by unfold g; fun_prop).intervalIntegrable _ _)]
  unfold f g
  rw [intervalIntegral.integral_ofReal,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal]
  ring

theorem shifted_limit {z : ℝ → ℂ} {b : ℝ} (hc : Continuous z)
    (hr : MeanZero fun t => (z t - b).re) (hi : MeanZero fun t => (z t - b).im) :
    Tendsto (cesaroMeanAt z) atTop (𝓝 (b:ℂ)) := by
  have h := (complex_limit (hc.sub continuous_const) hr hi).add_const (b:ℂ)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change ((T:ℂ)⁻¹ * ∫ s in (0:ℝ)..T, z s - b) + b = _
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,real_smul,
    mul_sub,inv_mul_cancel_left₀ (ofReal_ne_zero.mpr hT.ne'),sub_add_cancel]
  rfl

end Stability.Reward.Select
