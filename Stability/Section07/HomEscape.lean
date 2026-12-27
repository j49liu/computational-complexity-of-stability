import Mathlib

/-! # Escape in finite physical time in Theorem 7.3(ii)

A fixed positive increment at each hit and bounded losses between
hits force linear growth in angular time. Integrating separately on
the successive intervals gives the geometric series in the proof. -/

noncomputable section
namespace Stability.Homogeneous
open Real Set Filter MeasureTheory Topology

structure HitGrowth (B : ℝ → ℝ) (τ : ℕ → ℝ) (a T : ℝ) : Prop where
  continuous : ContinuousOn B (Ici 0)
  initial : B 0 = 0
  start : τ 0 = 0
  strict : StrictMono τ
  positive : 0 < a
  gap : ∀ n, τ (n+1) - τ n ≤ T
  gain : ∀ n, a ≤ B (τ (n+1)) - B (τ n)
  loss : ∀ n, ∀ t ∈ Icc (τ n) (τ (n+1)), B (τ n) - 1 ≤ B t

namespace HitGrowth

variable {B : ℝ → ℝ} {τ : ℕ → ℝ} {a T k : ℝ} (h : HitGrowth B τ a T)
include h

theorem nonneg (n : ℕ) : 0 ≤ τ n := h.start.symm.trans_le (h.strict.monotone (Nat.zero_le n))

theorem gap_pos : 0 < T := (sub_pos.mpr (h.strict (Nat.lt_succ_self 0))).trans_le (h.gap 0)

theorem hits (n : ℕ) : (n:ℝ) * a ≤ B (τ n) ∧ τ n ≤ (n:ℝ) * T := by
  induction n with
  | zero => simp [h.start,h.initial]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    constructor <;> linarith [ih.1,ih.2,h.gain n,h.gap n]

/-- Continuity on a compact interval prevents infinitely many hits
there, because their gains would be unbounded. -/
theorem times : Tendsto τ atTop atTop := by
  apply h.strict.monotone.tendsto_atTop_atTop
  intro t
  by_contra! ht
  have hc := h.continuous.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (M/a)
  exact ((div_lt_iff₀ h.positive).mp hn).not_ge
    ((h.hits n).1.trans (hM ⟨τ n,⟨h.nonneg n,(ht n).le⟩,rfl⟩))

theorem affine {t : ℝ} (ht : 0 ≤ t) : (a/T)*t - (a+1) ≤ B t := by
  have ex : ∃ j, t < τ j := (h.times.eventually (eventually_gt_atTop t)).exists
  have he := Nat.find_spec ex
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro hz
    rw [hz,h.start] at he
    exact ht.not_gt he)
  rw [hn] at he
  have lo := le_of_not_gt (Nat.find_min ex (show n < Nat.find ex by rw [hn]; omega))
  have hi := he.le.trans (h.hits (n+1)).2
  have hb := mul_le_mul_of_nonneg_left hi (div_pos h.positive h.gap_pos).le
  rw [Nat.cast_succ,mul_comm ((n:ℝ)+1),← mul_assoc,div_mul_cancel₀ _ h.gap_pos.ne'] at hb
  linarith [h.loss n t ⟨lo,he.le⟩,(h.hits n).1]

theorem tendsto : Tendsto B atTop atTop := by
  apply tendsto_atTop_mono' atTop (f₁ := fun t => (a/T)*t + -(a+1))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact h.affine ht
  exact tendsto_atTop_add_const_right _ _
    (tendsto_id.const_mul_atTop (div_pos h.positive h.gap_pos))

theorem radius : Tendsto (fun t => exp (B t)) atTop atTop :=
  tendsto_exp_atTop.comp h.tendsto

theorem interval {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    IntervalIntegrable (fun t => exp (-k * B t)) volume u v :=
  ContinuousOn.intervalIntegrable_of_Icc hv
    (continuousOn_const.mul (h.continuous.mono (fun _ hz => hu.trans hz.1))).rexp

theorem step (hk : 0 < k) (n : ℕ) :
    (∫ t in τ n..τ (n+1), exp (-k * B t)) ≤ T * exp k * exp (-k*a)^n := by
  have hn := (h.strict (Nat.lt_succ_self n)).le
  have upper (t : ℝ) (ht : t ∈ Icc (τ n) (τ (n+1))) :
      exp (-k * B t) ≤ exp k * exp (-k*a)^n := by
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have hm := mul_le_mul_of_nonneg_left (show (n:ℝ)*a - 1 ≤ B t by
      linarith [(h.hits n).1,h.loss n t ht]) hk.le
    linarith
  apply (intervalIntegral.integral_mono_on hn (h.interval (h.nonneg n) hn)
    intervalIntegrable_const upper).trans
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_assoc T]
  exact mul_le_mul_of_nonneg_right (h.gap n) (by positivity)

theorem partial_bound (hk : 0 < k) (n : ℕ) :
    (∫ t in (0:ℝ)..τ n, exp (-k * B t)) ≤ T * exp k * ∑ j ∈ Finset.range n, exp (-k*a)^j := by
  induction n with
  | zero => simp [h.start]
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,← intervalIntegral.integral_add_adjacent_intervals
      (h.interval le_rfl (h.nonneg n)) (h.interval (h.nonneg n)
        (h.strict (Nat.lt_succ_self n)).le)]
    exact add_le_add ih (h.step hk n)

theorem geometric (hk : 0 < k) (n : ℕ) :
    (∫ t in (0:ℝ)..τ n, exp (-k * B t)) ≤ T * exp k * ∑' j : ℕ, exp (-k*a)^j := by
  have hr : exp (-k*a) < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) h.positive)
  have hs := summable_geometric_of_lt_one (exp_pos _).le hr
  exact (h.partial_bound hk n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ (fun _ _ => by positivity)) (mul_pos h.gap_pos (exp_pos _)).le)

theorem integrable (hk : 0 < k) :
    IntegrableOn (fun t => exp (-k * B t)) (Ioi 0) := by
  apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
    (T * exp k * ∑' j : ℕ, exp (-k*a)^j) 0
    (fun n => (h.interval le_rfl (h.nonneg n)).1) h.times
  exact Eventually.of_forall (fun n => by
    simpa only [Real.norm_of_nonneg (exp_pos _).le] using h.geometric hk n)

/-- From initial radius one, physical time tends to a positive finite
limit while the radius diverges. -/
theorem physical (hk : 0 < k) :
    ∃ L : ℝ, 0 < L ∧ L ≤ T * exp k * ∑' j : ℕ, exp (-k*a)^j ∧
      Tendsto (fun u => ∫ t in (0:ℝ)..u, exp (-k * B t)) atTop (𝓝 L) ∧
      Tendsto (fun u => exp (B u)) atTop atTop := by
  have ht := intervalIntegral_tendsto_integral_Ioi 0 (h.integrable hk) tendsto_id
  refine ⟨_,?_,le_of_tendsto (ht.comp h.times) (Eventually.of_forall (h.geometric hk)),ht,h.radius⟩
  have hp : 0 < ∫ t in (0:ℝ)..1, exp (-k * B t) :=
    intervalIntegral.integral_pos zero_lt_one
      (continuousOn_const.mul (h.continuous.mono Icc_subset_Ici_self)).rexp
      (fun _ _ => (exp_pos _).le) ⟨0,left_mem_Icc.mpr zero_le_one,exp_pos _⟩
  apply hp.trans_le
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  exact intervalIntegral.integral_mono_interval le_rfl zero_le_one hu
    (Eventually.of_forall (fun _ => (exp_pos _).le)) (h.interval le_rfl (zero_le_one.trans hu))

end HitGrowth
end Stability.Homogeneous
