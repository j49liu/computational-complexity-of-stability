import Stability.Section01.Strict
import Stability.Section07.NetworkTests

/-! The joint classification, with the geometric
obligations stated before choosing either inspection polynomial. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial.Lift

theorem from_site {K : ℝ} (hK : 1 < K) (Z : Probe.Site K) (hd : Z.Decode) (hl : Z.Lifts)
    (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K := by
  obtain ⟨G⟩ := Z.realization hd hl
  obtain ⟨d₁,H⟩ := main_from_graph G
  obtain ⟨d₂,H'⟩ := StrictTaylor.from_graph G hK p
  refine ⟨max d₁ d₂,fun n => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := H n
  exact ⟨h₁,h₂,h₃,(H' n).1,fun d h => ⟨h₄ d (by omega),(H' n).2 d (by omega)⟩⟩

end Stability
