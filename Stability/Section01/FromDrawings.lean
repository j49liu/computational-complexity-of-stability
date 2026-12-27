import Stability.Section01.FromSections
import Stability.Section07.ChartEmbedded
import Stability.Section07.HomTheorem

/-! One fixed drawing for the interpreter suffices for Theorem 1.1.
Adding the countdown drawing gives both parts of Theorem 7.3. The
module ChartCircuit supplies both drawings. -/
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ}

theorem from_drawing (hK : 1 < K) (h : Chart.InterpreterDrawing K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K :=
  from_sections hK h.geometry p

namespace Homogeneous

theorem from_drawings (c : Chart.CountdownDrawing) (h : Chart.InterpreterDrawing K) :
    ∃ d₀ ≥ 3, ∀ n ≥ 2, ∀ d ≥ d₀,
      (AnnularReduction n d ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i))) ∧
      (Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i))) :=
  theorem_7_3 c.geometry h.geometry

end Homogeneous
end Stability
