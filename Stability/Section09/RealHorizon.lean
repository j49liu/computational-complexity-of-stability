import Stability.Section09.CapMean
import Stability.Section09.SLL.HGAS.Dynamics.FlowPointwiseErgodic
import Stability.Section09.SLL.HGAS.Dynamics.PeriodicOrbitAverages

/-! # Real horizons for time averages of bounded continuous observations -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

theorem short_error {f : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ t in atTop, ‖f t‖ ≤ C) :
    Tendsto (fun t => t⁻¹ * f t) atTop (𝓝 0) := by
  have hc := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C
  rw [zero_mul] at hc
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with t ht hp
  rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
  exact mul_le_mul_of_nonneg_left ht (inv_pos.mpr hp).le

theorem real_average {f : ℝ → ℝ} {C c : ℝ} (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hi : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹ * integralClock f (n+1:ℕ))
      atTop (𝓝 c)) : Avg f c := by
  let u := fun t : ℝ => ((⌊t⌋₊ + 1:ℕ):ℝ)
  have hu (t : ℝ) : t < u t := by simpa [u] using Nat.lt_floor_add_one t
  have hd (t : ℝ) (ht : 0 < t) : ‖u t - t‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hu t).le)]
    simp only [u,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le ht.le]
  have hr : Tendsto (fun t => t⁻¹ * u t) atTop (𝓝 1) := by
    have he := short_error (f := fun t => u t - t)
      ((eventually_gt_atTop _).mono hd)
    have h := he.add_const 1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [mul_sub,inv_mul_cancel₀ ht.ne',sub_add_cancel]
  have hsmall : Tendsto (fun t => t⁻¹ * ∫ s in t..u t, f s) atTop (𝓝 0) := by
    refine short_error (C := C) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x _ => hb x)).trans
    exact mul_le_of_le_one_right ((norm_nonneg _).trans (hb t)) (hd t ht)
  have h := (hr.mul (hi.comp tendsto_nat_floor_atTop)).sub hsmall
  rw [one_mul,sub_zero] at h
  refine h.congr fun t => ?_
  change t⁻¹ * u t * ((u t)⁻¹ * integralClock f (u t)) - _ = _
  have hp : u t ≠ 0 := by unfold u; positivity
  rw [mul_assoc,mul_inv_cancel_left₀ hp,← mul_sub]
  exact congrArg (t⁻¹ * ·) (sub_eq_of_eq_add
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 t) (hc.intervalIntegrable t (u t))).symm)

variable {X : Type} [TopologicalSpace X] {ϕ : Flow ℝ X}

theorem orbit_average (f : X →ᵇ ℝ) (x : X) {c : ℝ} (h : Tendsto
    (fun n : ℕ => integerOrbitAverageObservable ϕ f (n+1) x) atTop (𝓝 c)) :
    Avg (fun t => f (ϕ t x)) c := by
  simp only [integerOrbitAverageObservable_apply] at h
  exact real_average (f.continuous.comp (ϕ.continuous continuous_id continuous_const))
    (fun t => f.norm_coe_le_norm _) h


end Stability.Reward

