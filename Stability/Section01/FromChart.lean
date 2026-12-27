import Stability.Section01.FromSite
import Stability.Section07.ChartChain

/-! # Reduction to ordinary passages in a three-dimensional chart -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ} {F : Constants K} {r : ℚ}

theorem four_from_chart (P : Chart) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ))
    (hs : P.Sound F) (ha : P.Arcs F) (p : ℕ) :
    ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      AttractionInput 2 d p K (g e) ∧
      (ODE.LAS (Poly.field 2 (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field 2 (g e)) ↔ Index.Total e) := by
  obtain ⟨G⟩ := (P.site F r hr hw).realization (hs.forward hr hw).decode (ha.supplies.lifts hr hw)
  exact four_from_graph G p

theorem from_chart (hK : 1 < K) (P : Chart) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ))
    (hs : P.Sound F) (ha : P.Arcs F) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K :=
  from_site hK (P.site F r hr hw) (hs.forward hr hw).decode (ha.supplies.lifts hr hw) p

end Stability
