import Stability.Section09.RewardLemma

/-! # The reward on a periodic product trajectory -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

open Function

variable {T : ℝ}

theorem periodic_returns {X : Type} [TopologicalSpace X] {v : ℝ → X}
    (h : Periodic v T) (ht : 0 < T) : Returns v := by
  have hh : Tendsto (fun n : ℕ => n • T) atTop atTop := by
    simpa only [nsmul_eq_mul] using (tendsto_natCast_atTop_atTop.atTop_mul_const ht)
  exact ⟨⟨_,hh,tendsto_const_nhds.congr fun n => (h.nsmul n).eq.symm⟩,
    ⟨_,hh,tendsto_const_nhds.congr fun n => by
      simp only [neg_zero]; exact (h.nsmul n).neg_eq.symm⟩⟩

theorem periodic_average {f : ℝ → ℝ} (h : Periodic f T) (ht : 0 < T) (hc : Continuous f) :
    Avg f (T⁻¹ * integralClock f T) := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp (h.isBounded_of_continuous ht.ne' hc)
  exact real_average hc (fun t => hC _ ⟨t,rfl⟩) (tendsto_nat_average_intervalIntegral h ht hc)

theorem periodic_typical {w : ℝ → ℝ} {g : ℝ → Vec ι} (ht : 0 < T)
    (h : Periodic w T) (hg : Periodic g T) (hw : Continuous w) (hc : Continuous g)
    (hp : 0 < w 0) (hn : ∀ t, 0 ≤ w t) : Typical w g := by
  have hwi := intervalIntegral.integral_pos ht hw.continuousOn (fun t _ => hn t)
    ⟨0,left_mem_Icc.mpr ht.le,hp⟩
  refine ⟨⟨_,mul_pos (inv_pos.mpr ht) hwi,periodic_average h ht hw,?_⟩,fun i => ⟨T⁻¹ * integralClock (fun t => g t i) T,?_⟩⟩
  · have hr : Periodic (fun t => w (-t)) T :=
      fun t => by simp only [neg_add]; exact h.neg _
    have he : integralClock (fun t => w (-t)) T = integralClock w T := by
      rw [integralClock,intervalIntegral.integral_comp_neg,neg_zero,integralClock]
      simpa only [neg_add_cancel,zero_add] using h.intervalIntegral_add_eq (-T) 0
    change Avg _ (T⁻¹ * integralClock w T)
    rw [← he]
    exact periodic_average hr ht (hw.comp continuous_neg)
  · exact periodic_average (hg.comp (fun x => x i)) ht ((continuous_apply i).comp hc)

namespace Setup.Path
variable {N H : ℕ} {C : Setup N H} {e : ℕ} {v : ℝ → State N H} (h : C.Path e v)
include h

theorem shift (a : ℝ) : C.Path e (fun t => v (t+a)) :=
  ⟨fun t => h.unit (t+a),fun t => (h.deriv (t+a)).comp_add_const t a⟩

theorem low (hp : Periodic v T) (ht : 0 < T) (hq : 0 < label (v 0)) : C.R (v 0) ≤ -1 := by
  by_contra! hr
  have hi := periodic_typical ht (hp.comp C.W) (hp.comp (C.G (C.β e)))
    (C.w_form.contDiff.continuous.comp h.cont) ((C.g_cont _).comp h.cont)
    (h.positive hq hr) (fun t => C.nonnegative _)
  exact (h.select hq hr (periodic_returns hp ht) hi).2 T ht hp.eq

theorem low_all (hp : Periodic v T) (ht : 0 < T) (hq : 0 < label (v 0)) (a : ℝ) :
    C.R (v a) ≤ -1 := by
  have hh : Periodic (fun t => v (t+a)) T := by
    intro t
    change v (t + T + a) = v (t + a)
    rw [add_right_comm,hp]
  have he : label (v (0+a)) = label (v 0) := by
    rw [label,(h.constant _).1,(h.constant _).2,label]
  simpa only [zero_add] using (h.shift a).low hh ht (hq.trans_eq he.symm)

end Setup.Path

end Stability.Reward
