import Stability.AppendixD.ChosenClock

/-! # Signed estimates for the chosen rational grid -/
noncomputable section
namespace Stability.Isolation.Offsets.Plan.Choice
open Real Clock Grid ClockTime Passage

variable {f g : Test} {p : Plan f g} (z : p.Choice) {e : ℕ} {s k : ℝ}
    (hs : 0 < s) (hu : s ≤ z.limit e)

theorem both (hk : k = 1 ∨ k = 2) :
    Bound (z.oscillation hs hu) k (height (M p.L) s * H f g k e s)
      (remainder (M p.L) s (p.momentBound z.A e)) := by
  apply (z.base hs hu).scaled_bound
  exact p.grid_moment hs (hu.trans (z.cutoff e)) hk z.bound

theorem first :
    Bound (z.oscillation hs hu) 1 (height (M p.L) s*f e s)
      (remainder (M p.L) s (p.momentBound z.A e)) := by
  simpa [H] using z.both hs hu (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = 2)

theorem second :
    Bound (z.oscillation hs hu) 2 (height (M p.L) s*g e s)
      (remainder (M p.L) s (p.momentBound z.A e)) := by
  simpa [H] using z.both hs hu (Or.inr rfl : (2:ℝ) = 1 ∨ (2:ℝ) = 2)

theorem step {θ q : ℝ → ℝ} {a b ρ : ℝ} (hf : s ≤ f e s)
    (h : Phase θ q a b ρ (z.oscillation hs hu).phase) (ht : θ b = θ a + 2*π)
    (hr : ρ ≤ densityBound (M p.L) s z.A) (hr' : ρ ≤ height (M p.L) s*s/1024) :
    Step (height (M p.L) s*f e s) (q a) (q b) :=
  (z.small e s hs hu).step _ hf h ht (z.first hs hu) hr hr'

end Stability.Isolation.Offsets.Plan.Choice
