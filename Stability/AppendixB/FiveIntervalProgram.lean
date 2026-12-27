import Stability.AppendixB.FiveInterval
import Stability.AppendixB.FiveProgramMass

/-! # Appendix B. The interval bound for the coded array -/

noncomputable section
namespace Stability.Five

open Real Set Program

variable {k e N : ℕ} {r u : ℝ} {p : ℕ → ℝ} {y : ℝ → ℝ}

theorem amplitude_dyadic (k e n : ℕ) (hr : 0 < r) :
    0 ≤ amplitude k e n * r^n ∧
      amplitude k e n * r^n ≤ ((2:ℝ)^(n^2))⁻¹ * r^n := by
  unfold amplitude
  split
  · exact ⟨by positivity,le_rfl⟩
  · rw [zero_mul]
    exact ⟨le_rfl,by positivity⟩

theorem program_interval (hu : 0 < u) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hy : ContinuousOn y (Ici 0))
    (hd : ∀ t > 0, HasDerivAt y (g u t * ∑' n : ℕ, amplitude k e n * r^n *
      cos (ω r n * t + p n) * cos ((row n:ℝ) * y t)) t)
    (hN : |(N:ℝ) - 2/r^2| ≤ 1/2) :
    ∀ a b, 0 ≤ a → a < b →
    |y b - y a - amplitude k e N * r^N * cos (p N) *
      ∫ t in a..cut (ω r N) a b, amp u (row N) y t| ≤
      16 * (u*r + (1+row N) * (amplitude k e N * r^N)) := by
  have h₀ : amplitude k e 0 * r^0 = 0 := by simp [amplitude, active]
  intro a b ha hab
  exact five_interval (c := fun n => amplitude k e n * r^n) (p := p) hu hr hr' hN
    (fun _ hn => row_le hn) h₀ (fun n => amplitude_dyadic k e n hr) ha hab.le
    (hy.mono fun _ ht => ha.trans ht.1)
    (fun t ht => hd t (ha.trans_lt ht.1))

end Stability.Five

