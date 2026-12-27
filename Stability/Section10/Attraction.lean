import Stability.Section09.PolynomialFamily
import Stability.Section10.WeakClassification

/-! # Corollaries 10.2 and 10.3 with one threshold for every target degree -/
namespace Stability
open Plane DegreePad

/-- Polynomial LAS and GAS with the dynamical promises, and on the full domain. -/
theorem exact_degree_attraction :
    ∃ m₀, ∀ m ≥ m₀, ∀ d ≥ 2,
      Family m d ∧ Classification m (Promise m d) ∧ Classification m (Poly.Domain m d) := by
  obtain ⟨n,D,hD,h⟩ := Reward.source
  exact ⟨(n+2+D).choose D - 1,fun _ hm _ hd => h.degrees hD hm hd⟩

/-- Both answers exclude local positive-definite analytic functions
with nonpositive Lie derivative. -/
theorem no_weak_attraction :
    ∃ m₀, ∀ m ≥ m₀, ∀ d ≥ 2,
      Factor.Joint m d ∧ Classification m (Factor.Restricted m d) := by
  obtain ⟨n,D,hD,h⟩ := Reward.source
  exact ⟨_,Factor.no_weak_attraction hD h⟩

end Stability
