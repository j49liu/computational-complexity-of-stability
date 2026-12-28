import Stability.Section03.LSSigns

/-! The two Fourier tests for Lyapunov stability with an isolated equilibrium.
A term records both an integral power of the clock parameter and a natural
power of the input index. The complete list stays fixed as the index varies. -/
noncomputable section
namespace Stability.Isolation.Arithmetic
open Filter Real Rates.Universal

structure Term where
  re : ℚ
  im : ℚ
  inputPower : ℕ
  power : ℤ
  phase : Polynomial ℤ
  zero : phase.eval 0 = 0

def Term.eval (q : Term) (e : ℕ) (T : ℝ) : ℂ :=
  ((q.re : ℂ) + (q.im : ℂ) * Complex.I) * (e : ℂ)^q.inputPower * (T : ℂ)^q.power *
    Complex.exp (↑(2 * π * q.phase.eval₂ (Int.castRingHom ℝ) T) * Complex.I)

def Spectral (f : ℕ → ℝ → ℝ) : Prop :=
  ∃ terms : List Term, ∀ e T, 0 < T → (f e T : ℂ) =
    (terms.map (fun q => q.eval e T)).sum

/-- Row indices in the universal relation start at zero. Its label is j + 1. -/
def gamma (j : ℕ) : ℝ := 1 / (25 * (1 + 49 * ((j:ℝ) + 1)^2))

structure Tests (B G : ℕ → ℝ → ℝ) : Prop where
  specB : Spectral B
  specG : Spectral G
  nonneg : ∀ e T, 0 < T → 0 ≤ B e T
  upper : ∀ e T, 0 < T → G e T ≤ 1/4
  finite : ∀ e, Plane.Index.FiniteSection e → ∀ᶠ T in atTop, 1 ≤ B e T
  infinite : ∀ e, ¬ Plane.Index.FiniteSection e →
    ∃ C : ℝ, 0 < C ∧ ∃ᶠ T in atTop, B e T ≤ C / T^2
  rows : ∀ e, FiniteRows e → ∀ η : ℝ, 0 < η → ∀ᶠ T in atTop, G e T ≤ η
  row : ∀ e j, ¬ Set.Finite {n | U e (Nat.pair j n)} →
    ∃ᶠ T in atTop, 2 * gamma j ≤ G e T

end Stability.Isolation.Arithmetic
