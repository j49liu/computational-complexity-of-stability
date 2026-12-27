import Stability.Section03.LSInvariantFlow

/-! Small initial points have large clock parameters whenever an orbit
can cross the prescribed positive radial level. -/

noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ} {D J d : ℕ}
  (A : Coded P a D J d) {e : ℕ} {x : Space 2} {t η : ℝ}

theorem small (hη : 0 < η) (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Space 2, ‖x‖ < δ →
      X x < η ∧ Z x < 1 ∧ (0 < Z x → B ≤ (Z x)⁻¹) := by
  have hx : ∀ᶠ x : Space 2 in 𝓝 0, X x < η :=
    continuous_X.continuousAt.eventually (gt_mem_nhds (by simpa))
  have hz : ∀ᶠ x : Space 2 in 𝓝 0, Z x < 1 :=
    continuous_Z.continuousAt.eventually (gt_mem_nhds (by simp))
  have hb : ∀ᶠ x : Space 2 in 𝓝 0, Z x * B < 1 :=
    (continuous_Z.mul (continuous_const (y := B))).continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (hx.and (hz.and hb))
  refine ⟨δ,hδ,fun x hx => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h (y := x) (by simpa using hx)
  exact ⟨h₁,h₂,fun hp => by rw [← one_div,le_div_iff₀ hp,mul_comm];exact h₃.le⟩

theorem positive_of_passage (hx : X x < η) (ht : η ≤ X ((A.flow e).run x t)) :
    0 < Z x ∧ 0 < X x := by
  have h : ¬(Z x = 0 ∨ X x = 0) := by
    intro he
    rw [A.fixed he t] at ht
    exact hx.not_ge ht
  push Not at h
  exact ⟨(Z_nonneg x).lt_of_ne h.1.symm,(X_nonneg x).lt_of_ne h.2.symm⟩

end Stability.Pulses.Word.Coded

