import Stability.Section01.Dimension
import Stability.Section01.Promises
import Stability.Section03.LSTheorem
import Stability.Section07.Construction

/-! # Remaining hypothesis for the joint classification

The LS construction is supplied by Section 3. Only the four-dimensional
attraction construction remains in the statements below. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding

theorem main_from_attraction {K : ℝ}
    (ha : ∃ d₁, ∀ d : ℕ, d₁ ≤ d → AttractionConstruction 2 d K) :
    ∃ d₀, ∀ m : ℕ,
      ListResult (m+2) ∧ TaylorResult (m+2) ∧ NonpolyResult (m+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (m+2) d :=
  main_from_dimension_four Pulses.Word.pulse_family ha

theorem main_from_charts {K : ℝ}
    (ha : ∃ d₁, ∀ d : ℕ, d₁ ≤ d → Nonempty (Radial.ChartFamily 2 d K)) :
    ∃ d₀, ∀ m : ℕ,
      ListResult (m+2) ∧ TaylorResult (m+2) ∧ NonpolyResult (m+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (m+2) d := by
  obtain ⟨d₁,h⟩ := ha
  exact main_from_attraction (K := K) ⟨d₁,fun d hd => (Classical.choice (h d hd)).construction⟩

theorem promises_from_attraction {k : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (ha : ∃ d₁, ∀ d ≥ d₁, ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
      AttractionInput 2 d k K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e)) :
    ∃ d₀, ∀ n, StrongEntire (n+2) k K ∧ ∀ d ≥ d₀, StrongPolynomial (n+2) d k K := by
  obtain ⟨a,h₁⟩ := four_local k
  obtain ⟨b,h₂⟩ := ha
  exact promises_from_four hK ⟨max a b,fun d hd => ⟨h₁ d (by omega),h₂ d (by omega)⟩⟩

end Stability
