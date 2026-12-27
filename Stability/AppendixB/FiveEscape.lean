import Stability.AppendixB.FiveBarrier
import Stability.AppendixB.FiveIntervalCore

/-!
# Escape at exact resonance

Even an arbitrarily small positive resonant coefficient suffices. The
time needed for the excursion may depend on that coefficient.
-/

namespace Stability.Five
open Real Set Filter Topology intervalIntegral

variable {u j c E : ℝ} {y : ℝ → ℝ}

theorem integral_g (hu : 0 < u) {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in (0:ℝ)..b, g u t) = log (1+2*u*b)/2 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun s => log (1+2*u*s)/2) (g u t) t := by
    have ht' : 0 ≤ t := (uIcc_of_le hb ▸ ht : t ∈ Icc 0 b).1
    have hp : 0 < 1+2*u*t := by positivity
    convert ((((hasDerivAt_id' t).const_mul (2*u)).const_add 1).log hp.ne').div_const 2 using 1
    unfold g
    ring
  rw [integral_eq_sub_of_hasDerivAt hd ((g_cont hu le_rfl).intervalIntegrable_of_Icc hb)]
  simp

theorem integral_g_diverges (hu : 0 < u) :
    Tendsto (fun b : ℝ => ∫ t in (0:ℝ)..b, g u t) atTop atTop := by
  have hh : Tendsto (fun b : ℝ => 1+2*u*b) atTop atTop :=
    tendsto_atTop_mono (fun t => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*u))
  apply ((Real.tendsto_log_atTop.comp hh).atTop_div_const (by norm_num : (0:ℝ) < 2)).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact (integral_g hu hb).symm

theorem escape (hu : 0 < u) (hj : 0 < j) (hc : 0 < c)
    (hy : ContinuousOn y (Ici 0)) (hz : y 0 = 0)
    (h : ∀ b, 0 < b → |y b - y 0 - c * ∫ t in (0:ℝ)..b, amp u j y t| ≤ E) :
    ∃ b ≥ 0, π/(3*j) ≤ |y b| := by
  by_contra! hn
  have hupp (b : ℝ) (hb : 0 < b) : c/2 * (∫ t in (0:ℝ)..b, g u t) ≤ π/(3*j) + E := by
    have hl : (∫ t in (0:ℝ)..b, (1/2:ℝ) * g u t) ≤ ∫ t in (0:ℝ)..b, amp u j y t := by
      refine intervalIntegral.integral_mono_on hb.le
        ((continuousOn_const.mul (g_cont hu le_rfl)).intervalIntegrable_of_Icc hb.le)
        ((amp_cont hu le_rfl (hy.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc hb.le) ?_
      intro t ht
      rw [mul_comm,amp]
      apply mul_le_mul_of_nonneg_left _ (g_pos hu ht.1).le
      have ht' : |j*y t| ≤ π/3 := by
        rw [abs_mul,abs_of_pos hj]
        have hs := (lt_div_iff₀ (by positivity : 0 < 3*j)).mp (hn t ht.1)
        linarith
      rw [← cos_abs,← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) ht'
    rw [intervalIntegral.integral_const_mul] at hl
    have hm := (abs_le.mp (h b hb)).1
    rw [hz] at hm
    linarith [mul_le_mul_of_nonneg_left hl hc.le,(abs_lt.mp (hn b hb.le)).2]
  have hv := (integral_g_diverges hu).const_mul_atTop (by positivity : 0 < c/2)
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hv.eventually (eventually_gt_atTop (π/(3*j)+E)))).exists
  exact (not_lt_of_ge (hupp b hb)) hb'

end Stability.Five
