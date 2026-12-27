import Stability.Section05.PeriodHomotopy
import Stability.Section05.PeriodPoles

/-! # Monodromy of concentric circles

The regular part of the connection is analytic in a disk. The angular
and radial equations commute there in the sense of flat transport.
This supplies the radial conjugacy in the shrinking-circle argument. -/
noncomputable section
namespace Stability.Period.Pole
open Filter Set Topology
open scoped Matrix.Norms.Operator

theorem circle_zero (r : ℝ) : circle r 0 = r := by simp [circle]

theorem circle_one (r : ℝ) : circle r 1 = r := by
  simp [circle,Complex.exp_two_pi_mul_I]

theorem circle_cont : Continuous (fun p : ℝ × ℝ => circle p.1 p.2) := by
  unfold circle
  fun_prop

theorem circle_radial (r t : ℝ) :
    HasDerivAt (fun s => circle s t) (circle 1 t) r := by
  exact (hasDerivAt_id' r).ofReal_comp.mul_const _

theorem circle_deriv (r t : ℝ) : HasDerivAt (circle r) (turn * circle r t) t := by
  have h := (((hasDerivAt_id' t).const_mul (2 * Real.pi)).ofReal_comp.mul_const
    Complex.I).cexp.const_mul (r:ℂ)
  convert! h using 1
  unfold turn circle
  push_cast
  ring

variable {R : ℂ → M} {δ : ℝ}

def radial (R : ℂ → M) (r t : ℝ) := (r:ℂ)⁻¹ • R (circle r t)

def mixed (R : ℂ → M) (r t : ℝ) := turn • (circle 1 t • deriv R (circle r t))

theorem angle_deriv {r : ℝ} (hr : r ∈ Ioo 0 δ)
    (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) (t : ℝ) :
    HasDerivAt (fun b => angular R b t) (mixed R r t) r := by
  have hj := h (circle r t) (by rw [Metric.mem_ball,dist_zero_right,radius hr.1]; exact hr.2)
  exact (hj.differentiableAt.hasDerivAt.scomp r (circle_radial r t)).const_smul turn

theorem radial_deriv {r : ℝ} (hr : r ∈ Ioo 0 δ)
    (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) (t : ℝ) :
    HasDerivAt (radial R r)
      (mixed R r t + angular R r t * radial R r t - radial R r t * angular R r t) t := by
  have hj := h (circle r t) (by rw [Metric.mem_ball,dist_zero_right,radius hr.1]; exact hr.2)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  convert! (hj.differentiableAt.hasDerivAt.scomp t (circle_deriv r t)).const_smul
    (r:ℂ)⁻¹ using 1
  unfold mixed angular radial
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm turn (r:ℂ)⁻¹,
    add_sub_cancel_right,smul_smul,smul_smul]
  congr 1
  unfold circle
  push_cast
  field_simp

theorem circle_joint {r : ℝ} (hr : r ∈ Ioo 0 δ)
    (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) : Variation.Joint (angular R) r ∧
    Variation.Joint (mixed R) r := by
  have hj (t : ℝ) := h (circle r t)
    (by rw [Metric.mem_ball,dist_zero_right,radius hr.1]; exact hr.2)
  constructor
  · intro t _
    exact ((hj t).continuousAt.comp (f := fun z : ℝ × ℝ => circle z.1 z.2)
      (x := (r,t)) circle_cont.continuousAt).const_smul turn
  intro t _
  have hc : ContinuousAt (fun z : ℝ × ℝ => circle 1 z.2) (r,t) :=
    (circle_deriv 1 t).continuousAt.comp (x := (r,t)) (f := Prod.snd) continuousAt_snd
  exact (hc.smul ((hj t).deriv.continuousAt.comp (f := fun z : ℝ × ℝ => circle z.1 z.2)
    (x := (r,t)) circle_cont.continuousAt)).const_smul turn

theorem angular_cont {r : ℝ} (hr : r ∈ Ioo 0 δ)
    (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) : ContinuousOn (angular R r) Picard.I :=
  fun _ ht => ((circle_joint hr h).1.time ht).continuousWithinAt

theorem circle_family (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) :
    ∃ W : ℝ → ℝ → M, ∀ r ∈ Ioo 0 δ, Parallel (angular R r) (W r) := by
  classical
  refine ⟨fun r => if hr : r ∈ Ioo 0 δ then
    Classical.choose (parallel_exists (angular_cont hr h)) else 0, ?_⟩
  intro r hr
  simp only [hr, ↓reduceDIte]
  exact Classical.choose_spec (parallel_exists (angular_cont hr h))

theorem circle_conjugate {W : ℝ → ℝ → M} (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ))
    (hw : ∀ r ∈ Ioo 0 δ, Parallel (angular R r) (W r))
    {a b : ℝ} (ha : a ∈ Ioo 0 δ) (hb : b ∈ Ioo 0 δ) :
    ∃ P Q : M, P * Q = 1 ∧ W b 1 = Q * W a 1 * P := by
  apply conjugate_on (V := fun r => W r 1) (S := fun r => radial R r 0)
    (convex_Ioo 0 δ) _ _ ha hb
  · intro r hr
    have hj := h (circle r 0)
      (by rw [Metric.mem_ball,dist_zero_right,radius hr.1]; exact hr.2)
    have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    exact ((Complex.continuous_ofReal.continuousAt.inv₀ hn).smul
      (hj.continuousAt.comp (f := fun x => circle x 0) (circle_radial r 0).continuousAt)
      ).continuousWithinAt
  intro r hr
  have he : ∀ᶠ s in 𝓝 r, s ∈ Ioo 0 δ := isOpen_Ioo.mem_nhds hr
  have hj := circle_joint hr h
  have hv := Parallel.variation_of_flat hj.1 hj.2
    (he.mono (fun s hs t _ => angle_deriv hs h t))
    (he.mono (fun s hs => hw s hs)) (fun t _ => radial_deriv hr h t)
  simpa only [radial,circle_one,circle_zero] using hv

theorem circle_based {r : ℝ} {U : ℝ → M} (hr : r ∈ Ioo 0 δ)
    (h : AnalyticOnNhd ℂ R (Metric.ball 0 δ)) (hu : Parallel (angular R r) U) :
    BasedLoop R (U 1) := by
  obtain ⟨W,hw⟩ := circle_family h
  have hδ := hr.1.trans hr.2
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  rw [hu.unique (hw _ hr) (angular_cont hr h) (right_mem_Icc.mpr zero_le_one)]
  exact ⟨W,he.mono hw,he.mono (fun _ hs => circle_conjugate h hw hr hs)⟩

end Stability.Period.Pole
