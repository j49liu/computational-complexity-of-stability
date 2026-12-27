import Stability.Section07.HomDecay
import Stability.Section09.SLL.HGAS.Dynamics.PositiveIntegralClockUniformLower
import Plane.Orbit

/-! # Physical time for a direction with decaying logarithmic gain

The multiplier for the clock is extended constantly to negative angular
times. This extension gives an inverse differentiable at zero and has no
effect on the forward physical trajectory. -/

noncomputable section
namespace Stability.Homogeneous
open Plane Real Filter Topology Set

structure Decay (B : ℝ → ℝ) (C c : ℝ) : Prop where
  continuous : ContinuousOn B (Ici 0)
  positive : 0 < c
  bound : ∀ t, 0 ≤ t → B t ≤ C - c*t

namespace Decay
variable {B : ℝ → ℝ} {C c α k : ℝ} (h : Decay B C c)
include h

theorem upper (t : ℝ) (ht : 0 ≤ t) : B t ≤ C :=
  (h.bound t ht).trans (sub_le_self _ (mul_nonneg h.positive.le ht))

theorem tendsto : Tendsto B atTop atBot := by
  apply tendsto_atBot_mono' atTop (f₁ := fun t => -(c*t) + C)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [add_comm,sub_eq_add_neg] using h.bound t ht
  exact tendsto_atBot_add_const_right _ _
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h.positive))

theorem amplification {t : ℝ} (ht : 0 ≤ t) : exp (B t) ≤ exp C :=
  exp_le_exp.mpr (h.upper t ht)

theorem radius : Tendsto (fun t => exp (B t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp h.tendsto

theorem clock (hα : 0 < α) (hk : 0 ≤ k) :
    HGAS.PositiveIntegralClock (fun t => α * exp (-k * B (max t 0))) := by
  have hc : Continuous (fun t : ℝ => B (max t 0)) :=
    h.continuous.comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right t _))
  refine HGAS.positiveIntegralClock_of_uniformLowerBound
    (continuous_const.mul (continuous_const.mul hc).rexp)
    (mul_pos hα (exp_pos (-k*C))) (fun t => ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (h.upper _ (le_max_right t _)) (neg_nonpos.mpr hk))) hα.le

theorem physical (hα : 0 < α) (hk : 0 ≤ k) :
    Tendsto (fun u => α * ∫ t in (0:ℝ)..u, exp (-k * B t)) atTop atTop := by
  apply (h.clock hα hk).tendsto_atTop.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  rw [HGAS.integralClock,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu]
  intro t ht
  simp only [max_eq_left ht.1]

end Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
  {x : E} {B : ℝ → ℝ} {C c k : ℝ}

/-- The angular parametrization of one orbit. For degree d, take k = d−1
and the scale factor equal to the initial radius raised to −k. -/
def AngularPath (F : E → E) (x : E) (B : ℝ → ℝ) (k : ℝ) :=
  ∃ (α : ℝ) (y : ℝ → E), 0 < α ∧ y 0 = x ∧
    ∀ t : ℝ, 0 ≤ t → ‖y t‖ = ‖x‖ * exp (B t) ∧
      HasDerivAt y ((α * exp (-k * B t)) • F (y t)) t

theorem AngularPath.solve (p : AngularPath F x B k) (h : Decay B C c) (hk : 0 ≤ k) :
    ∃ γ : ℝ → E, ODE.Solves F x γ ∧ Tendsto γ atTop (𝓝 0) ∧
      ∀ t, 0 ≤ t → ‖γ t‖ ≤ ‖x‖ * exp C := by
  obtain ⟨α,y,hα,h₀,hy⟩ := p
  let clock := h.clock hα hk
  let τ := clock.orderIso.symm
  refine ⟨y ∘ τ,⟨by simp [τ,h₀],?_⟩,?_,?_⟩
  · intro t ht
    have hn : 0 ≤ τ t := clock.symm_nonneg ht
    have hd : HasDerivAt τ ((α * exp (-k * B (τ t)))⁻¹) t := by
      simpa only [τ,max_eq_left (clock.symm_nonneg ht)] using clock.symm_hasDerivAt t
    have he := (hy _ hn).2.scomp t hd
    rw [inv_smul_smul₀ (mul_pos hα (exp_pos _)).ne'] at he
    exact he.hasDerivWithinAt
  · have hl : Tendsto y atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hr : Tendsto (fun t => ‖x‖ * exp (B t)) atTop (𝓝 0) := by
        simpa using h.radius.const_mul ‖x‖
      exact hr.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (hy t ht).1.symm)
    exact hl.comp clock.symm_tendsto_atTop
  intro t ht
  have hn : 0 ≤ τ t := clock.symm_nonneg ht
  rw [Function.comp_apply,(hy _ hn).1]
  exact mul_le_mul_of_nonneg_left (h.amplification hn) (norm_nonneg _)

end Stability.Homogeneous
