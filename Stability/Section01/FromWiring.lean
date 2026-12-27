import Stability.Section01.FromChart
import Stability.Section07.ChartWiring

/-! # Main theorems from the geometric network

Wiring is an outstanding mathematical hypothesis. The proofs
construct the approximation, calibration, tests, and both directions
of the passage from finite blocks to the radial system. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ} (hK : 1 < K) (h : Chart.Wiring K)
include hK h

theorem four_from_wiring (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      AttractionInput 2 d p K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e) := by
  obtain ⟨P,_,_,hr,hw,ho,ha⟩ := h.chart hK
  exact four_from_chart P hr hw ho ha p

theorem from_wiring (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K := by
  obtain ⟨P,_,_,hr,hw,ho,ha⟩ := h.chart hK
  exact from_chart hK P hr hw ho ha p

end Stability
