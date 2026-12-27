import Stability.Section05.PeriodRadial

/-! # Analyticity of the gauge coefficient and the three residue systems -/
noncomputable section
namespace Stability.Period.Pole
open Set
open scoped Matrix.Norms.Operator

theorem numerator_analytic (z : ℂ) : AnalyticAt ℂ numerator z := by
  have e : numerator = fun w => numerator 0 + w • (!![-1/4,0; 0,1/4] : M) := by
    funext w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [numerator] <;> ring
  rw [e]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem coefficient_analytic {w : ℂ} (hw : 1 + w ^ 2 ≠ 0) :
    AnalyticAt ℂ coefficient w :=
  ((analyticAt_const.add (analyticAt_id.pow 2)).inv hw).smul (numerator_analytic w)

theorem norm_root {z : ℂ} (hz : z ^ 2 = -1) : ‖z‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← norm_pow,hz]; simp)

theorem finite_analytic {z : ℂ} (hz : z^2 = -1) :
    AnalyticOnNhd ℂ (atFinite z) (Metric.ball 0 2) := by
  intro w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  have hn : 2*z + w ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_mul,norm_root hz] at hw
    norm_num at hw
  exact ((analyticAt_const.add analyticAt_id).inv hn).smul
    ((numerator_analytic (z+w)).comp (f := fun b => z+b) (analyticAt_const.add analyticAt_id))

theorem infinity_analytic : AnalyticOnNhd ℂ atInfinity (Metric.ball 0 1) := by
  intro w hw
  rw [Metric.mem_ball,dist_zero_right] at hw
  have hn : 1 + w^2 ≠ 0 := by
    intro he
    exact hw.ne (norm_root (eq_neg_of_add_eq_zero_right he))
  have e : atInfinity = fun z => (1+z^2)⁻¹ •
      ((!![1/4,0;0,-1/4] : M) + z • (!![0,1/2;1/8,0] : M)) := by
    funext z
    unfold atInfinity
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e]
  exact ((analyticAt_const.add (analyticAt_id.pow 2)).inv hn).smul
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const))

theorem finite_circle {z : ℂ} (hz : z^2 = -1) {r : ℝ} (hr : r ∈ Ioo 0 2)
    {U : ℝ → M} (hu : Parallel (angular (atFinite z) r) U) :
    (U 1).trace = 2 ∧ (U 1).det = 1 :=
  (circle_based hr (finite_analytic hz) hu).finite hz

theorem infinity_circle {r : ℝ} (hr : r ∈ Ioo 0 1)
    {U : ℝ → M} (hu : Parallel (angular atInfinity r) U) : (U 1).trace = 0 :=
  (circle_based hr infinity_analytic hu).infinity

theorem rotated_finite {z c : ℂ} (hz : z^2 = -1) (hc : ‖c‖ = 1)
    {U : ℝ → M} (hu : Parallel (angular (fun w => atFinite z (c*w)) 1) U) :
    (U 1).trace = 2 ∧ (U 1).det = 1 := by
  have h : AnalyticOnNhd ℂ (fun w => atFinite z (c*w)) (Metric.ball 0 2) := by
    intro w hw
    rw [Metric.mem_ball,dist_zero_right] at hw
    have h' := finite_analytic hz (c*w)
      (by rw [Metric.mem_ball,dist_zero_right,norm_mul,hc,one_mul]; exact hw)
    exact h'.comp (f := fun b => c*b) (analyticAt_const.mul analyticAt_id)
  obtain ⟨W,ht,hw⟩ := circle_based (show (1:ℝ) ∈ Ioo 0 2 by constructor <;> norm_num) h hu
  obtain ⟨ht',hd'⟩ := pole_invariants (h 0 (by simp)).continuousAt ht hw
  rw [ht',hd',mul_zero]
  exact finite_invariants hz

end Stability.Period.Pole
