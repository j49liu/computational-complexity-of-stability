import Stability.Section10.MomentArcs

/-! # Forward completeness and uniform boundedness of the lift

A finite-arc estimate gives a uniform bound on the maximal forward
evolution wherever it is defined. Bounded continuation gives the
whole half-line. Compactness passes boundedness through the two
polynomial coordinate maps. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {f : ι → Poly ι}
    (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D) (h₀ : original f 0 = 0) (hi : Inward D f)

include hd hf h₀ hi

theorem diagonal_forward (M : ℝ) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ p : Space ι D, ‖p‖ ≤ M →
      (∃ γ, ODE.Solves (diagonal (value f)) p γ) ∧
      ∀ γ, ODE.Solves (diagonal (value f)) p γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B := by
  obtain ⟨B,hB⟩ := arc_bound hd hf hi M hM
  have hl := diagonal_smooth (D := D) f
  have hz := diagonal_zero hf h₀
  let F := LocalFlow.evolution hl hz
  have hr : ODE.Realizes F (diagonal (value f)) := LocalFlow.realizes hl hz
  refine ⟨B,fun p hp => ?_⟩
  have hb : ∀ t, 0 ≤ t → F.live p t → ‖F.run p t‖ ≤ B := by
    intro t ht ht'
    obtain ⟨γ,hγ⟩ := (show LocalFlow.Live (diagonal (value f)) p t from ht')
    change ‖LocalFlow.run (diagonal (value f)) p t‖ ≤ B
    rw [hγ.value hl.locallyLipschitz]
    exact hB p hp t ht γ hγ
  have ha := F.continuation p B hb
  refine ⟨⟨_,hr.solve p ha⟩,fun γ hγ t ht => ?_⟩
  rw [← (hr.maximal p γ hγ t ht).2]
  exact hb t ht (ha t ht)

theorem bounded_diagonal (p : Space ι D) :
    ∃ γ R, ODE.Solves (diagonal (value f)) p γ ∧ ∀ t, 0 ≤ t → ‖γ t‖ ≤ R := by
  obtain ⟨B,hB⟩ := diagonal_forward hd hf h₀ hi ‖p‖ (norm_nonneg _)
  obtain ⟨⟨γ,hγ⟩,hb⟩ := hB p le_rfl
  exact ⟨γ,B,hγ,hb γ hγ⟩

theorem forward (M : ℝ) :
    ∃ B : ℝ, ∀ Y : State ι D, ‖Y‖ ≤ M →
      (∃ γ, ODE.Solves (evaluated D f) Y γ) ∧
      ∀ γ, ODE.Solves (evaluated D f) Y γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ B := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : State ι D) M).exists_bound_of_continuousOn
    continuous_pack.continuousOn
  obtain ⟨R,hR⟩ := diagonal_forward hd hf h₀ hi (max C 0) (le_max_right _ _)
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space ι D) R).exists_bound_of_continuousOn
    continuous_unpack.continuousOn
  rw [evaluated_eq]
  refine ⟨B,fun Y hY => ?_⟩
  have hp : ‖pack Y‖ ≤ max C 0 := (hC Y (by simpa using hY)).trans (le_max_left _ _)
  obtain ⟨⟨γ,hγ⟩,hb⟩ := hR (pack Y) hp
  have h₁ : 1 ≤ D := by omega
  refine ⟨⟨unpack ∘ γ,by simpa only [unpack_pack] using unpack_solves h₁ hγ⟩,?_⟩
  intro η hη t ht
  have he : ‖pack (η t)‖ ≤ R := hb _ (pack_solves h₁ hη) t ht
  simpa only [unpack_pack] using hB (pack (η t)) (by simpa using he)

theorem gas_of_inward (A : Tracking.Cutoff (original f) (diagonal (D := D) (value f))) :
    ODE.GAS (evaluated D f) ↔ ODE.GAS (original f) :=
  gas_iff hd hf A (bounded_diagonal hd hf h₀ hi)

end Stability.Moments.Polynomial
