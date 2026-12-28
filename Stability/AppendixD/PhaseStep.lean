import Stability.AppendixD.ClockTime

/-! # Replacing the corrected phase by its initial value

The angular speed may vary during the passage. The error estimates
are expressed in the clock variable, so they are independent of the
minimum physical angular speed.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Set intervalIntegral Passage

structure Wave (B : ℝ) where
  value : ℝ → ℝ → ℝ
  cont : ∀ x, Continuous (fun t => value t x)
  size : ∀ t x, |value t x| ≤ B
  lip : ∀ t x y, |value t y - value t x| ≤ 2*B*|y-x|

variable {a b B ρ l : ℝ} {θ p : ℝ → ℝ} {W : Wave B}

theorem Wave.nonneg (W : Wave B) : 0 ≤ B := (abs_nonneg _).trans (W.size 0 0)

def Wave.mean (W : Wave B) (θ : ℝ → ℝ) (a b x : ℝ) :=
  ∫ t in θ a..θ b, W.value t x

structure Phase (θ p : ℝ → ℝ) (a b ρ : ℝ) (W : Wave B) : Prop where
  arc : Interval θ a b
  error : 0 ≤ ρ
  cont : ContinuousOn p (Icc a b)
  deriv : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt p v t ∧
    0 ≤ q ∧ |v - W.value (θ t) (p t)*q| ≤ ρ*q

theorem Phase.move (h : Phase θ p a b ρ W) {t : ℝ} (ht : t ∈ Icc a b) :
    |p t - p a| ≤ 8*(B+ρ) := by
  refine (h.arc.part ht).drift ⟨h.cont.mono (Icc_subset_Icc_right ht.2),?_⟩
    (add_nonneg W.nonneg h.error)
  intro u hu
  obtain ⟨q,v,hq,hv,hq',he⟩ := h.deriv u ⟨hu.1,hu.2.trans_le ht.2⟩
  refine ⟨q,v,hq,hv,?_⟩
  have hg := mul_le_mul_of_nonneg_right (W.size (θ u) (p u)) hq'
  have hh := abs_sub_abs_le_abs_sub v (W.value (θ u) (p u)*q)
  rw [abs_mul,abs_of_nonneg hq'] at hh
  linarith

theorem Phase.freeze (h : Phase θ p a b ρ W) :
    |p b - p a - W.mean θ a b (p a)| ≤ 8*(ρ+2*B*(8*(B+ρ))) := by
  have hb := W.nonneg
  have hr := h.error
  refine h.arc.freeze (W.cont (p a)) h.cont (by positivity) ?_
  intro t ht
  obtain ⟨q,v,hq,hv,hq',he⟩ := h.deriv t ht
  refine ⟨q,v,hq,hv,?_⟩
  have h₁ := (W.lip (θ t) (p a) (p t)).trans
    (mul_le_mul_of_nonneg_left (h.move (Ioo_subset_Icc_self ht)) (by positivity))
  have h₂ := abs_sub_le v (W.value (θ t) (p t)*q) (W.value (θ t) (p a)*q)
  rw [← sub_mul,abs_mul,abs_of_nonneg hq'] at h₂
  linarith [mul_le_mul_of_nonneg_right h₁ hq']

theorem Phase.step (h : Phase θ p a b ρ W) (hl : 0 < l)
    (small : 8*(B+ρ) ≤ 1/32) (error : 8*(ρ+2*B*(8*(B+ρ))) ≤ l/32)
    (avg : |W.mean θ a b (p a) - l*sin (p a)| ≤ l/32) : Step l (p a) (p b) := by
  refine ⟨hl,(h.move (right_mem_Icc.mpr h.arc.order)).trans small,?_⟩
  linarith [h.freeze,abs_sub_le (p b - p a) (W.mean θ a b (p a)) (l*sin (p a))]

end Stability.Isolation.ClockTime
