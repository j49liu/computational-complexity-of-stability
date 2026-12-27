import Stability.Section09.ProductBound
import Stability.Section09.ProductLift

/-! # Lemma 9.3. The reward dichotomy on the product of spheres -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

open Rates.Universal

theorem lemma_9_3 :
    ∃ N H, ∃ C : Setup N H,
      VForm (withInputs C.Z) ∧ Form C.R ∧
      (∀ (e : ℕ) (q : ℝ), ∃ ϕ : Flow ℝ (level N H q), Generates ϕ (C.Z e (C.β e))) ∧
      (∀ (e : ℕ) (q : ℝ), 0 < q → ¬Missing e q →
        ∀ ϕ : Flow ℝ (level N H q), Generates ϕ (C.Z e (C.β e)) →
          ∀ μ : InvariantProbabilityMeasure ϕ,
            (∫ v, C.R v.val ∂(μ.measure : Measure (level N H q))) ≤ -1) ∧
      ∀ (e j : ℕ), ¬ U e j →
        ∃ v, C.Path e v ∧ ∀ t, label (v t) = scale j ∧ 4 ≤ C.R (v t) := by
  obtain ⟨N,H,⟨C⟩⟩ := setup_exists
  exact ⟨N,H,C,C.z_inputs,C.r_form,fun e q => C.flow e (C.β e) q,
    fun _ _ => C.invariant_bound,fun _ _ => C.high⟩

end Stability.Reward

