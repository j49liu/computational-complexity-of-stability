import Stability.Section01.FromChart
import Stability.Section07.ChartAssembly

/-! The local section conditions suffice for the reduction.
ChartCircuit constructs those sections in three coordinates. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ} (hK : 1 < K) (h : Chart.Geometry K)
include h

theorem four_from_sections (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      AttractionInput 2 d p K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e) := by
  obtain ⟨P,_,_,hr,hw,ho,ha⟩ := h.chart
  exact four_from_chart P hr hw ho ha p

include hK in
theorem from_sections (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K := by
  obtain ⟨P,_,_,hr,hw,ho,ha⟩ := h.chart
  exact from_chart hK P hr hw ho ha p

end Stability
