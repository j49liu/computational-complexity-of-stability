import Stability.Section03.LSTheorem
import Stability.Section12.Certificates

/-! No uniformly semidecidable family of certificates covers LS or
its complement, even on the promised instances of Theorem 3.1. -/
namespace Stability.Certificates
open Plane Pad Power Scalar Rates Rates.Separation PowerPadding

theorem lyapunov (k : ℕ) : ∃ d₀, ∀ n,
    (Incomplete (LocalGaussian (n+2) k) (Taylor.Holds (n := n+2) ODE.LS) ∧
     Incomplete (LocalGaussian (n+2) k) (fun i => ¬Taylor.Holds (n := n+2) ODE.LS i)) ∧
    ∀ d ≥ d₀,
      Incomplete (LocalInput (n+2) d k) (fun i => ODE.LS (Poly.field (n+2) i)) ∧
      Incomplete (LocalInput (n+2) d k) (fun i => ¬ODE.LS (Poly.field (n+2) i)) := by
  obtain ⟨d₀,h⟩ := lyapunov_stability k
  exact ⟨d₀,fun n =>
    ⟨both (fun Q hQ => (h n).gaussian.2 Q (piTwo_piThree hQ)),fun d hd =>
      both (fun Q hQ => ((h n).exact_promised d hd).2 Q (piTwo_piThree hQ))⟩⟩

end Stability.Certificates
