import Stability.Section10.IsolatedDegree
import Stability.AppendixD.Rotations
import Stability.Section08.IsolatedFinal

/-! # Corollary 10.4 with one dimension threshold for both families -/
namespace Stability
open Plane Scalar Rates

/-- Choose a single degree and the first jet in Proposition D.1.
The dimension of the quadratic lift is then independent of the
target degree and the reduction input. -/
theorem Isolation.isolated_polynomial_ls : Isolation.AllDegrees := by
  obtain ⟨a,h⟩ := Isolation.general_four 1
  exact (h (max a 2) (le_max_left _ _)).all_degrees (le_max_right _ _)

theorem corollary_10_4 :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ d ≥ 2, CompleteOn PiThree
        (fun i => Poly.Domain n d i ∧ ∀ x, Poly.field n i x = 0 → x = 0)
        (fun i => ODE.LS (Poly.field n i))) ∧
      (∀ d ≥ 3, Odd d → CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
          ∀ x, Poly.field n i x = 0 → x = 0)
        (fun i => ODE.LS (Poly.field n i))) := by
  obtain ⟨a,ha⟩ := Isolation.isolated_polynomial_ls
  obtain ⟨b,hb⟩ := Uniform.isolated_homogeneous_ls
  exact ⟨max a b,fun n hn => ⟨ha n (by omega),hb n (by omega)⟩⟩

end Stability
