import Stability.Section10.DegreeSink

/-! # Decay from the homogeneous Lyapunov inequality -/
noncomputable section
namespace Stability.Factor
open Plane Set Filter Topology DegreePad
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

structure Energy (F : E → E) (V : E → ℝ) (a b : ℝ) : Prop where
  pos : 0 < a
  upper_pos : 0 < b
  compare : ∀ x, a * ‖x‖^2 ≤ V x ∧ V x ≤ b * ‖x‖^2
  smooth : Differentiable ℝ V
  diss : ∀ x, fderiv ℝ V x (F x) ≤ -2 * ‖x‖^2 * V x

namespace Energy
variable {a b : ℝ} {V : E → ℝ} (h : Energy F V a b) {x : E} {v : ℝ → E}
include h

theorem nonneg (x : E) : 0 ≤ V x :=
  (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.compare x).1

theorem small {ε : ℝ} (hε : 0 < ε) (hx : V x < a*ε^2) : ‖x‖ < ε := by
  have hsq := lt_of_mul_lt_mul_left ((h.compare x).1.trans_lt hx) h.pos.le
  nlinarith [norm_nonneg x]

theorem drop (hv : ODE.Solves F x v) {l r c : ℝ} (hl : 0 ≤ l) (hr : l ≤ r)
    (hc : ∀ t ∈ Ico l r, -2 * ‖v t‖^2 * V (v t) ≤ -c) :
    V (v r) ≤ V (v l) - c * (r-l) := by
  let B := fun t => V (v l) - c * (t-l)
  have hb (t) : HasDerivAt B (-c) t := by
    simpa [B] using (((hasDerivAt_id' t).sub_const l).const_mul c).const_sub (V (v l))
  refine image_le_of_deriv_right_le_deriv_boundary (f := V ∘ v)
    (f' := fun t => fderiv ℝ V (v t) (F (v t))) (B := B) (B' := fun _ => -c)
    (h.smooth.continuous.comp_continuousOn
      (hv.2.continuousOn.mono (fun t ht => hl.trans ht.1)))
    ?_ (by simp [B]) (fun t _ => (hb t).continuousAt.continuousWithinAt)
    (fun t _ => (hb t).hasDerivWithinAt) (fun t ht => (h.diss _).trans (hc t ht))
    (right_mem_Icc.mpr hr)
  intro t ht
  have ht' := hl.trans ht.1
  exact ((h.smooth _).hasFDerivAt.comp_hasDerivWithinAt t (hv.2 t ht')).mono
    (Ici_subset_Ici.mpr ht')

theorem decrease (hv : ODE.Solves F x v) {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r) :
    V (v r) ≤ V (v l) := by
  simpa using h.drop hv hl hr (c := 0) (fun t _ => by
    rw [neg_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (h.nonneg _))

theorem cost (hv : ODE.Solves F x v) {t q : ℝ} (ht : 0 ≤ t) (hq : 0 < q) (hvq : q ≤ V (v t)) :
    V (v t) ≤ V x - (2 * (q/b) * q) * t := by
  have hp := h.upper_pos
  have h₁ := h.drop hv le_rfl ht (c := 2 * (q/b) * q) (by
    intro s hs
    have hv' := hvq.trans (h.decrease hv hs.1 hs.2.le)
    have h₂ : q/b ≤ ‖v s‖^2 := (div_le_iff₀' hp).mpr (hv'.trans (h.compare _).2)
    simp only [neg_mul]
    exact neg_le_neg (mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
      hv' hq.le (by positivity)))
  simpa only [hv.1,sub_zero] using h₁

theorem trivial : Trivial F := by
  intro x v hv T ht hr t h₀
  have hx : V x ≤ 0 := by
    by_contra! hn
    have hc := h.cost hv ht.le hn (by rw [hr])
    rw [hr] at hc
    have hp := h.upper_pos
    linarith [show 0 < 2 * (V x/b) * V x * T by positivity]
  have hb := h.decrease hv le_rfl h₀
  rw [hv.1] at hb
  have hh := (h.compare (v t)).1.trans (hb.trans hx)
  by_contra hn
  exact (mul_pos h.pos (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge hh

theorem gas (hf : ∀ x, ∃ v, ODE.Solves F x v) : ODE.GAS F := by
  have ha := h.pos
  have hb := h.upper_pos
  constructor
  · intro ε hε
    have h₀ : V 0 = 0 := le_antisymm (by simpa using (h.compare 0).2) (h.nonneg _)
    obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp (h.smooth 0).continuousAt
      (a * ε^2) (by positivity)
    refine ⟨δ,hδ,fun x hx => ⟨hf x,fun v hv t ht => h.small hε ?_⟩⟩
    apply (h.decrease hv le_rfl ht).trans_lt
    rw [hv.1]
    simpa [h₀,Real.norm_eq_abs,abs_of_nonneg (h.nonneg x)] using hg (x := x) (by simpa)
  intro x
  obtain ⟨v,hv⟩ := hf x
  refine ⟨v,hv,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  let q := a*ε^2
  have hq : 0 < q := by unfold q; positivity
  let c := 2 * (q/b) * q
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_gt_atTop (V x/c)] with t ht ht'
  rw [dist_zero_right]
  apply h.small hε
  by_contra! hn
  have hu : V (v t) ≤ V x - c*t := h.cost hv ht hq hn
  linarith [h.nonneg (v t),(div_lt_iff₀' hc).mp ht']

end Energy
end Stability.Factor
