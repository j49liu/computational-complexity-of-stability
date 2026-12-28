import Stability.AppendixD.Clock.Kernel

/-! # Exact signed jump cancellation on the clock circle

The sum of the jumps is zero. Thus the linear terms in the periodic
representation sum to zero. The remaining terms give exactly the
prescribed offsets in turns and the regularized cotangents. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Set MeasureTheory

structure Schedule (ι : Type) [Fintype ι] where
  endpoint : ι → ℝ
  interior : ∀ i, endpoint i ∈ Ioo 0 (2*π)
  residue : ι → ℝ
  jump : ι → ℝ
  opposite : ∀ i, residue i * jump i < 0
  balanced : ∑ i, jump i = 0
  start : ℝ
  constant : ℝ

namespace Schedule
variable {ι : Type} [Fintype ι] (S : Schedule ι)

def width (i : ι) := -S.residue i / (2*S.jump i)

theorem width_pos (i : ι) : 0 < S.width i := by
  rcases mul_neg_iff.mp (S.opposite i) with h|h
  · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.1) (mul_neg_of_pos_of_neg (by norm_num) h.2)
  exact div_pos (neg_pos.mpr h.1) (by have := h.2; positivity)

theorem amplitude (i : ι) : -2*S.jump i * S.width i = S.residue i := by
  have h : S.jump i ≠ 0 := right_ne_zero_of_mul (S.opposite i).ne
  unfold width
  field_simp

theorem principal_jump (i : ι) : π * S.residue i / S.width i = -(2*π*S.jump i) := by
  rw [← S.amplitude i]
  have hp := S.width_pos i
  field_simp

def pulse (i : ι) (t : ℝ) :=
  (-S.residue i/2) / den (S.width i ^ 2) (t-S.endpoint i)

def velocity (t : ℝ) := ∑ i, S.pulse i t

def wave (i : ι) (t : ℝ) :=
  S.jump i * (2*smooth (S.width i) (t-S.endpoint i) + π - S.endpoint i)

def primitive (t : ℝ) := S.constant + 2*π*S.start + ∑ i, S.wave i t

theorem periodic : Function.Periodic S.primitive (2*π) := by
  intro t
  unfold primitive wave
  simp only [add_sub_right_comm t _ _,smooth_periodic _ _]

theorem wave_deriv (i : ι) (t : ℝ) :
    HasDerivAt (S.wave i) (S.pulse i t - S.jump i) t := by
  have h := (smooth_deriv (S.width_pos i) (t-S.endpoint i)).comp_sub_const t (S.endpoint i)
  apply ((((h.const_mul 2).add_const π).sub_const (S.endpoint i)).const_mul (S.jump i)).congr_deriv
  rw [pulse,← S.amplitude i]
  ring

theorem primitive_deriv (t : ℝ) : HasDerivAt S.primitive (S.velocity t) t := by
  have h := HasDerivAt.fun_sum (A := S.wave) (u := Finset.univ)
    (fun i _ => S.wave_deriv i t)
  rw [Finset.sum_sub_distrib,S.balanced,sub_zero] at h
  exact h.const_add _

theorem continuous : Continuous S.primitive :=
  continuous_iff_continuousAt.mpr fun t => (S.primitive_deriv t).continuousAt

theorem velocity_continuous : Continuous S.velocity := by
  unfold velocity
  apply continuous_finsetSum
  intro i _
  apply Continuous.div continuous_const
  · unfold den
    fun_prop
  exact fun t => (den_pos (sq_pos_of_pos (S.width_pos i)) _).ne'

theorem mean_zero (t : ℝ) : (∫ u in t..(t+2*π), S.velocity u) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => S.primitive_deriv u) (S.velocity_continuous.intervalIntegrable _ _),
    S.periodic,sub_self]

def crossed (i : ι) (t : ℝ) := if S.endpoint i < t then S.jump i else 0

def offset (t : ℝ) := S.start + ∑ i, S.crossed i t

def rounded (i : ι) (t : ℝ) :=
  S.residue i / S.width i * arctan (S.width i * cotHalf (t-S.endpoint i))

theorem wave_formula (i : ι) {t : ℝ} (ht : t ∈ Icc 0 (2*π)) (hne : t ≠ S.endpoint i) :
    S.wave i t = 2*π*S.crossed i t - t*S.jump i + S.rounded i t := by
  have h : S.residue i / S.width i = -2*S.jump i := by
    rw [← S.amplitude i,mul_div_cancel_right₀ _ (S.width_pos i).ne']
  obtain ⟨hl,hr⟩ := S.interior i
  unfold wave crossed rounded
  rw [h]
  rcases hne.lt_or_gt with h|h
  · rw [ite_eq_right h.not_gt,smooth_left (S.width_pos i) (by linarith [ht.1]) (by linarith)]
    ring
  rw [ite_eq_left h,smooth_right (S.width_pos i) (by linarith) (by linarith [ht.2])]
  ring

theorem arc_formula {t : ℝ} (ht : t ∈ Icc 0 (2*π)) (hne : ∀ i, t ≠ S.endpoint i) :
    S.primitive t = S.constant + 2*π*S.offset t + ∑ i, S.rounded i t := by
  unfold primitive offset
  simp_rw [fun i => S.wave_formula i ht (hne i)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,S.balanced]
  ring

end Schedule
end Stability.Isolation.Clock
