import Stability.AppendixC.SlitKernel

/-! # The integration constant and the one-turn estimate

For an arbitrary entire primitive J, values of J at starting points on
the negative real ray approaching zero lie in a fixed compact ball.
A cluster point gives one integration constant simultaneously for every
radius. This avoids any assumption about the singular endpoint. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology MeasureTheory
open Complex (I)
variable {p q u a t σ : ℝ} {F J : ℂ → ℂ}

private theorem increment {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ} {m : ℝ → ℝ}
    (hd : ∀ v, HasDerivAt f (g v) v) (hg : Continuous g) (hm : Continuous m)
    (he : ∀ v ∈ Icc a b, ‖g v‖ ≤ m v) :
    ‖f b - f a‖ ≤ ∫ v in a..b, m v := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hg.intervalIntegrable _ _)]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (intervalIntegral.integral_mono_on hab (hg.norm.intervalIntegrable _ _)
      (hm.intervalIntegrable _ _) he)

theorem ray_increment (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hf : Differentiable ℂ F) (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hu : exp u ≤ 4*q^4) (ht : t ≤ u) :
    ‖H p q (ray u) * (J (ray u) - J (ray t))‖ ≤ 12*q^2 := by
  have hd (v : ℝ) : HasDerivAt (fun s => H p q (ray u) * J (ray s))
      (H p q (ray u) * kernel p q F (ray v)) v := by
    simpa only [Function.comp_def,mul_one] using
      ((hJ (ray v)).comp v (ray_deriv v)).const_mul (H p q (ray u))
  rw [mul_sub]
  refine (increment ht hd ?_ ?_ (fun v hv => ray_bound h hF hu hv.2)).trans (ray_integral h.qpos ht)
  · exact continuous_const.mul ((kernel_cont p q hf).comp (by unfold ray; fun_prop))
  fun_prop

theorem small_primitive (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hf : Differentiable ℂ F) :
    ∃ J : ℂ → ℂ, (∀ w, HasDerivAt J (kernel p q F w) w) ∧
      ∀ u, exp u ≤ 4*q^4 → ‖H p q (ray u) * J (ray u)‖ ≤ 12*q^2 := by
  obtain ⟨J,hJ⟩ := primitive (p := p) (q := q) hf
  let u₀ := log (4*q^4)
  have hq := h.qpos
  have hu₀ : exp u₀ ≤ 4*q^4 := (exp_log (by positivity)).le
  let y (n : ℕ) := J (ray (u₀ - n))
  have hy (n : ℕ) : y n ∈ Metric.closedBall (J (ray u₀)) (12*q^2 / ‖H p q (ray u₀)‖) := by
    rw [Metric.mem_closedBall,dist_comm,dist_eq_norm,le_div_iff₀'
      (by rw [H_ray]; exact exp_pos _),← norm_mul]
    exact ray_increment h hF hf hJ hu₀ (sub_le_self _ (Nat.cast_nonneg _))
  obtain ⟨j,_,φ,hφ,hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hy
  refine ⟨fun z => J z - j,fun z => (hJ z).sub_const j,fun u hu => ?_⟩
  apply le_of_tendsto ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hlim)).norm)
  have hinf : Tendsto (fun n => (φ n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  filter_upwards [hinf.eventually (eventually_ge_atTop (u₀-u))] with n hn
  exact ray_increment h hF hf hJ hu (show u₀ - φ n ≤ u by linarith)

theorem arc_increment (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hf : Differentiable ℂ F) (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hu : exp u ≤ 4*q^4) (hs : σ = 1 ∨ σ = -1) (ha : a ∈ Icc 0 π) :
    ‖H p q (chart u σ a) * (J (chart u σ a) - J (ray u))‖ ≤ 9*q := by
  have hd (v : ℝ) : HasDerivAt (fun s => H p q (chart u σ a) * J (chart u σ s))
      (H p q (chart u σ a) * (kernel p q F (chart u σ v) * ((σ:ℂ)*I))) v :=
    ((hJ (chart u σ v)).comp v (chart_deriv u σ v)).const_mul _
  rw [mul_sub,← chart_zero u σ]
  refine (increment ha.1 hd ?_ ?_ (fun _ => arc_bound h hF hu hs ha.2)).trans (arc_integral h.qpos ha.1)
  · exact continuous_const.mul (((kernel_cont p q hf).comp
      (by unfold chart; fun_prop)).mul continuous_const)
  fun_prop

theorem strip_bound (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hf : Differentiable ℂ F) (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hu : exp u ≤ 4*q^4) (hs : σ = 1 ∨ σ = -1) (ha : a ∈ Icc 0 π)
    (hr : ‖H p q (ray u) * J (ray u)‖ ≤ 12*q^2) :
    ‖H p q (chart u σ a) * J (chart u σ a)‖ ≤ 10*q := by
  have hl : ‖H p q (chart u σ a)‖ ≤ ‖H p q (ray u)‖ := by
    rw [H_norm hs,H_ray,exp_le_exp,height,height,cos_zero,mul_one]
    exact add_le_add_right (mul_le_of_le_one_right
      (mul_nonneg (sq_nonneg _) (exp_pos _).le) (cos_le_one _)) _
  have hb := arc_increment h hF hf hJ hu hs ha
  rw [mul_sub] at hb
  have hr' : ‖H p q (chart u σ a) * J (ray u)‖ ≤ 12*q^2 := by
    rw [norm_mul] at hr ⊢
    exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hr
  refine (norm_le_norm_sub_add _ (H p q (chart u σ a) * J (ray u))).trans ?_
  nlinarith [h.qpos,h.small]

end Stability.Slit
