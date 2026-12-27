import Stability.Section03.LSReadout

/-! A lift on a physical time interval, with slices in angular time. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Real Set Stability.Pulses.Lie Coordinate

structure Lifted (D : Formula) (F : Four) (ℓ e : ℕ) (t : Time)
    (p : ℝ → Point) (S : Set ℝ) (θ φ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn θ S
  clock : ∀ s ∈ S, HasDerivAt θ (value (p s) D * chi ℓ (p s)) s
  slice : ∀ a ∈ S, ∀ b ∈ S, a ≤ b →
    ∃ r, Arc D F ℓ e t r (θ a) (θ b) ∧
      (r (θ a)).x = (wSq (p a),φ a) ∧ (r (θ b)).x = (wSq (p b),φ b)

end Stability.Pulses.Word
