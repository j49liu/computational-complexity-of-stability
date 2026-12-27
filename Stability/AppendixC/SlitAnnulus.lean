import Stability.AppendixC.SlitBounds
import Stability.AppendixC.Turns

/-! # Entry into the annulus in Appendix C -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
variable {p q C t a b x y : ℝ} {s u : ℝ → ℝ}

structure Radial (C q : ℝ) (s u : ℝ → ℝ) : Prop where
  cost : C ∈ Icc (0:ℝ) (2+1/1000)
  label : 0 < q
  pos : ∀ t, 0 ≤ t → 0 < s t
  upper : ∀ t, 0 ≤ t → u t ≤ 1-q
  deriv : ∀ t, 0 ≤ t → HasDerivAt s (radial q C (s t) (u t)) t

namespace Radial

variable (h : Radial C q s u)
include h

theorem tends {d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hb : ∀ t, a ≤ t → d ≤ rate q C (s t) (u t)) :
    Tendsto s atTop (𝓝 0) := by
  have hv : ∀ x, a ≤ x → HasDerivAt (fun y => (s y)⁻¹) (rate q C (s x) (u x)) x :=
    fun x hx => reciprocal (h.pos x (ha.trans hx)) (h.deriv x (ha.trans hx))
  have hlow : ∀ᶠ t : ℝ in atTop, d*(t-a) ≤ (s t)⁻¹ := by
    filter_upwards [eventually_gt_atTop a] with t ht
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ ht
      (fun x hx => (hv x hx.1).continuousAt.continuousWithinAt) (fun x hx => hv x hx.1.le)
    have hm := hb x hx.1.le
    rw [he] at hm
    have hm' := (le_div_iff₀ (sub_pos.mpr ht)).mp hm
    linarith [inv_pos.mpr (h.pos a ha)]
  have hb' := tendsto_atTop_mono' atTop hlow
    ((tendsto_atTop_add_const_right atTop (-a) tendsto_id).const_mul_atTop hd)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_atTop_zero.comp hb'

theorem large_label (hq : 1/1000 ≤ q) : Tendsto s atTop (𝓝 0) := by
  have hq₀ := h.label
  refine h.tends (a := 0) le_rfl (d := q^4/1000) (by positivity) (fun x hx => ?_)
  have hm := mul_le_mul_of_nonneg_left ((h.upper x hx).trans
    (show 1-q ≤ 1-1/1000 by linarith)) h.cost.1
  have hm' := mul_le_mul_of_nonneg_right h.cost.2 (show (0:ℝ) ≤ 1-1/1000 by norm_num)
  refine le_trans ?_ (rate_bound (h.pos x hx))
  have ht := mul_le_mul_of_nonneg_left (hm.trans hm') (show 0 ≤ q^4 by positivity)
  linarith [show 0 ≤ q^4 by positivity]

theorem low_or_high (ht : 0 ≤ t) (hs : s t ≤ q^4/3 ∨ 4*q^4 ≤ s t) :
    q^4 ≤ rate q C (s t) (u t) := by
  have hq := h.label
  have hm : C*u t ≤ 2+1/1000 :=
    (mul_le_of_le_one_right h.cost.1 ((h.upper t ht).trans (by linarith))).trans h.cost.2
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ q^4 by positivity)
  have ht' := h.pos t ht
  unfold rate
  rcases hs with hl|hh
  · have h₁ : 3*q^4 ≤ q^8 / s t := by
      rw [le_div_iff₀ ht']
      linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ q^4 by positivity)]
    linarith
  have h₁ : 0 ≤ q^8/s t := by positivity
  linarith [show 0 ≤ q^4 by positivity]

theorem trap (ha : 0 ≤ a) (hb : s a ≤ b) (hbound : b ≤ q^4/3 ∨ 4*q^4 ≤ b)
    (ht : a ≤ t) : s t ≤ b := by
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => b) (B' := fun _ => 0)
    (a := a) (b := t)
    (fun x hx => (h.deriv x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (h.deriv x (ha.trans hx.1)).hasDerivWithinAt) hb
    (fun _ => hasDerivAt_const _ _) (fun x hx he => ?_) (right_mem_Icc.mpr ht)
  have h₁ := h.pos x (ha.trans hx.1)
  have h₂ := h.low_or_high (ha.trans hx.1) (by rwa [he])
  have h₃ := mul_pos (lt_of_lt_of_le (by have := h.label; positivity) h₂) (sq_pos_of_pos h₁)
  have hr : radial q C (s x) (u x) = -rate q C (s x) (u x) * s x ^ 2 := by
    unfold radial rate
    field_simp
    ring
  rw [hr,neg_mul]
  exact neg_neg_of_pos h₃

theorem small_entry (ha : 0 ≤ a) (hs : s a ≤ q^4/3) : Tendsto s atTop (𝓝 0) := by
  have hq := h.label
  exact h.tends ha (d := q^4) (by positivity) (fun t ht =>
    h.low_or_high (ha.trans ht) (Or.inl (h.trap ha hs (Or.inl le_rfl) ht)))

theorem annulus (hne : ¬ Tendsto s atTop (𝓝 0)) :
    q < 1/1000 ∧ ∃ a, 0 ≤ a ∧ ∀ t, a ≤ t → s t ∈ Icc (q^4/3) (4*q^4) := by
  refine ⟨lt_of_not_ge (fun hq => hne (h.large_label hq)),?_⟩
  have hq := h.label
  have he : ∃ a, 0 ≤ a ∧ s a ≤ 4*q^4 := by
    by_contra! h'
    exact hne (h.tends (a := 0) le_rfl (d := q^4) (by positivity)
      (fun t ht => h.low_or_high ht (Or.inr (h' t ht).le)))
  obtain ⟨a,ha,hb⟩ := he
  exact ⟨a,ha,fun t ht => ⟨le_of_not_ge (fun hs => hne (h.small_entry (ha.trans ht) hs)),
    h.trap ha hb (Or.inr le_rfl) ht⟩⟩

end Radial

theorem Small.annulus (h : Small p q) (hx : x ∈ Icc (q^4/3) (4*q^4)) :
    1/(1+p*x) ∈ Icc (1/2:ℝ) 1 ∧ x/(1+p*x) ∈ Icc (q^4/5) (4*q^4) := by
  have hq := h.qpos
  have hp := h.pos
  have hx' : 0 < x := (show 0 < q^4/3 by positivity).trans_le hx.1
  have h₁ : p*x ≤ 4*q^3 := by
    apply (mul_le_mul h.ple.le hx.2 hx'.le (by positivity)).trans
    field_simp
    exact le_rfl
  have h₂ : 1+p*x ≤ 5/3 := by linarith [pow_le_pow_left₀ hq.le h.small.le 3]
  have h₃ : 1 ≤ 1+p*x := by linarith [mul_pos hp hx']
  refine ⟨⟨?_,div_le_self (by norm_num) h₃⟩,
    ?_,(div_le_self hx'.le h₃).trans hx.2⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ q^4 by positivity),hx.1]

end Stability.Slit
