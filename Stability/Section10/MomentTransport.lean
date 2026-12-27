import Stability.Section10.MomentCoordinates

/-! # Forward existence and bounds under changes of coordinates -/

noncomputable section

namespace Stability.Moments.Polynomial

open Plane

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → X} {G : Y → Y}
    (A : X ≃L[ℝ] Y) (h : ∀ x, A (F x) = G (A x))

include h

theorem inverse_field (y : Y) : A.symm (G y) = F (A.symm y) := by
  apply A.injective
  rw [A.apply_symm_apply, h, A.apply_symm_apply]

theorem transport_solves {x : X} {γ : ℝ → X} :
    ODE.Solves F x γ ↔ ODE.Solves G (A x) (A ∘ γ) := by
  refine ⟨map_flow A h _ _, fun hg => ?_⟩
  have hγ := map_flow A.symm (inverse_field A h) _ _ hg
  simpa [Function.comp_def] using hγ

theorem transport_bounds
    (hb : ∀ M : ℝ, ∃ B : ℝ, ∀ y : Y, ‖y‖ ≤ M →
      (∃ γ, ODE.Solves G y γ) ∧ ∀ γ, ODE.Solves G y γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B) :
    ∀ M : ℝ, ∃ B : ℝ, ∀ x : X, ‖x‖ ≤ M →
      (∃ γ, ODE.Solves F x γ) ∧ ∀ γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B := by
  intro M
  obtain ⟨B, hB⟩ := hb (‖A.toContinuousLinearMap‖ * M)
  refine ⟨‖A.symm.toContinuousLinearMap‖ * B, fun x hx => ?_⟩
  have ha : ‖A x‖ ≤ ‖A.toContinuousLinearMap‖ * M :=
    (A.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  obtain ⟨⟨η, hη⟩, hu⟩ := hB (A x) ha
  refine ⟨⟨A.symm ∘ η, ?_⟩, fun γ hγ t ht => ?_⟩
  · simpa only [A.symm_apply_apply] using map_flow A.symm (inverse_field A h) _ _ hη
  have hb' : ‖A (γ t)‖ ≤ B := hu _ (map_flow A h x γ hγ) t ht
  have hi := (A.symm.toContinuousLinearMap.le_opNorm (A (γ t))).trans
    (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))
  simpa using hi

end Stability.Moments.Polynomial
