import Stability.Section03.LSTransport

/-! Error on one slot. We distribute the missing time uniformly over
the slot and transport the difference through the exact elementary flow. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set MeasureTheory intervalIntegral

theorem corrected_duration {k : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hk : Continuous k) (hp : ∀ s, 0 ≤ k s) (hd : remaining k b a ≤ c) :
    ∃ (r : ℝ) (u : ℝ → ℝ), 0 ≤ r ∧ r*(b-a) = c - remaining k b a ∧
      u a = c ∧ u b = 0 ∧
      ∀ s ∈ Icc a b, u s ∈ Icc (0:ℝ) c ∧ HasDerivAt u (-(k s + r)) s := by
  let r := (c - remaining k b a)/(b-a)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hab.le)
  have he : r*(b-a) = c - remaining k b a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  refine ⟨r,fun s => remaining k b s + r*(b-s),hr,he,by dsimp; linarith,
    by simp [remaining],fun s h => ?_⟩
  constructor
  · have h₀ : 0 ≤ remaining k b s := integral_nonneg_of_forall h.2 hp
    have h₁ : remaining k b s ≤ remaining k b a :=
      intervalIntegral.integral_mono_interval h.1 h.2 le_rfl
        (Eventually.of_forall hp) (hk.intervalIntegrable _ _)
    exact ⟨add_nonneg h₀ (mul_nonneg hr (sub_nonneg.mpr h.2)),
      (add_le_add h₁ (mul_le_mul_of_nonneg_left (sub_le_sub_left h.1 _) hr)).trans
        (by linarith)⟩
  · have hu : HasDerivAt (remaining k b) (-k s) s := integral_hasDerivAt_left
      (hk.intervalIntegrable s b) hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    convert! hu.add (((hasDerivAt_id' s).const_sub b).const_mul r) using 1
    ring

theorem single_slot {k : ℝ → ℝ} {a b B M C δ d : ℝ} {x v : ℝ → State} {g : Kind}
    (hab : a < b) (hk : Continuous k) (hp : ∀ s, 0 ≤ k s)
    (hd : remaining k b a ≤ c) (hd' : c - remaining k b a ≤ C)
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (v s) s)
    (hs : ∀ s ∈ Icc a b, ∀ u ∈ Icc (0:ℝ) c, Safe g (u*d) (x s) ∧ |u*d| ≤ B)
    (hf : ∀ s ∈ Icc a b, ‖d • g.field (x s)‖ ≤ M)
    (he : ∀ s ∈ Icc a b, ‖v s - k s • (d • g.field (x s))‖ ≤ δ) :
    ‖x b - g.atTime (c*d) (x a)‖ ≤ (4+exp 1+B)*(δ*(b-a) + C*M) := by
  obtain ⟨r,u,hr,hr',ha,hb,hu⟩ := corrected_duration hab hk hp hd
  have huv : ∀ s ∈ Icc a b, HasDerivAt (fun y => u y*d) (-((k s + r)*d)) s := by
    intro s h
    simpa only [neg_mul] using (hu s h).2.mul_const d
  have hv : ∀ s ∈ Icc a b, ‖v s - ((k s + r)*d) • g.field (x s)‖ ≤ δ+r*M := by
    intro s h
    rw [mul_smul,add_smul,← sub_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact add_le_add (he s h) (mul_le_mul_of_nonneg_left (hf s h) hr)
  have h := transport_bound (k := g) (r := fun s => (k s + r)*d) hab.le hB hx huv
    (fun s h => hs s h _ (hu s h).1) hv
  rw [hb,ha,zero_mul,Kind.start] at h
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hle := mul_le_mul_of_nonneg_right (hr'.le.trans hd') hM
  linarith

end Stability.Pulses.Word
