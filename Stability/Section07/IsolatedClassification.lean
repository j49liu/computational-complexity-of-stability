import Stability.AppendixD.Rotations
import Stability.Section07.IsolatedEven

/-! # Theorem 7.4. The isolated homogeneous classification -/
namespace Stability.Isolation
open Plane

theorem theorem_7_4 :
    (∀ n d i, Even d → HomogeneousInput n d i → ¬ ODE.LS (Poly.field n i)) ∧
    ∃ d₀, ∀ n ≥ 2, ∀ d ≥ d₀, Odd d →
      OddFamily n d ∧
      CompleteOn Scalar.SigmaTwo (HomogeneousInput n d) (fun i => ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => HomogeneousInput n d i ∧ OddOrbits (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) := by
  refine ⟨fun _ _ _ hd hi => Poly.homogeneous_even_not_ls hd hi.1 hi.2.1 hi.2.2,?_⟩
  obtain ⟨d₀,h⟩ := homogeneous_four
  refine ⟨d₀,fun n hn d hd ho => ?_⟩
  obtain ⟨hf,hc⟩ := odd_higher_of_four h n hn d hd ho
  exact ⟨hf,hc,hf.complete_with_orbits⟩

end Stability.Isolation
