import Stability.Section01.FromRouting
import Stability.Section07.Reference
import Stability.Section07.RationalChoices

/-! The common geometric input for Theorems 1.1 and 4.1.
It asks for the chart graph, two tests and the reference executions,
with no polynomial tables, physical dynamics or exponent choices. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ} (R : Probe.Realization K)
include R

theorem four_from_graph (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      AttractionInput 2 d p K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e) := by
  obtain ⟨d₀,H⟩ := Inspection.degrees _ R.geometry p
  refine ⟨d₀,fun d hd => ?_⟩
  obtain ⟨D,hD⟩ := H d hd
  exact D.with_jet hD

theorem main_from_graph :
    ∃ d₀, ∀ m : ℕ,
      ListResult (m+2) ∧ TaylorResult (m+2) ∧ NonpolyResult (m+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (m+2) d := by
  obtain ⟨_,_,_,_,hj,hl,hs,hr⟩ := Inspection.physical _ R.geometry
  exact main_from_routing hj hl hs hr

theorem promises_from_graph (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n, StrongEntire (n+2) p K ∧ ∀ d ≥ d₀, StrongPolynomial (n+2) d p K := by
  obtain ⟨_,_,_,_,hj,hl,hs,hr⟩ := Inspection.physical _ R.geometry
  exact promises_from_routing hj hl hs hr hK.le p

end Stability
