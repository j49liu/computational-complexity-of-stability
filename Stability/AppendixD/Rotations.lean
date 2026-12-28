import Stability.AppendixD.Arithmetic
import Stability.AppendixD.Compiler.GeneralInput
import Stability.AppendixD.GeneralPhysicalArcs
import Stability.AppendixD.HomPhysical
import Stability.AppendixD.FromArcs

/-! # Proposition D.1. Two rotations with a unique equilibrium

The choice of the degree precedes the choice of the program index.
The number of coordinates in the common encoding is the physical
dimension minus two. Both bounds are uniform in the extra coordinates.
-/
namespace Stability.Isolation
open Plane

theorem general_four (k : ℕ) : ∃ d₀, ∀ d ≥ d₀, Family 2 d k := by
  obtain ⟨B,G,t⟩ := Arithmetic.tests
  obtain ⟨p⟩ := (Offsets.plans t).1
  obtain ⟨z⟩ := p.choose_clock
  obtain ⟨d⟩ := Compiler.rows z
  exact general_from_arcs t d.valid (fun _ _ _ hf => (d.general_input hf).arcs hf) k

theorem homogeneous_four : ∃ d₀, ∀ d ≥ d₀, Odd d → OddFamily 2 d := by
  obtain ⟨B,G,t⟩ := Arithmetic.tests
  obtain ⟨p⟩ := (Offsets.plans t).2
  obtain ⟨z⟩ := p.choose_clock
  obtain ⟨d⟩ := Compiler.rows z
  exact homogeneous_from_arcs t d.valid d.stops (fun _ _ hf => d.hom_arcs t hf)

theorem proposition_D_1 :
    (∀ k, ∃ d₀, ∀ n d, d₀ ≤ d → Family (n+2) d k) ∧
    (∃ d₀, ∀ n d, d₀ ≤ d → Odd d → OddFamily (n+2) d) := by
  constructor
  · intro k
    obtain ⟨d₀,h⟩ := higher_of_four (general_four k)
    exact ⟨d₀,fun n d hd => ((h n).1 d hd).1⟩
  obtain ⟨d₀,h⟩ := homogeneous_four
  exact ⟨d₀,fun n d hd ho => (h d hd ho).extend ho (by omega)⟩

end Stability.Isolation
