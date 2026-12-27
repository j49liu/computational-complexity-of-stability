import Stability.Section09.AffineInstance
import Stability.Section09.SLL.HGAS.Algebra.FiniteEuclidean
import Stability.Section09.SLL.HGAS.Dynamics.Recurrence

/-! # Data and assertions in the three parts of Lemma 9.2

The first input is the enumeration index. The second input starts at one.
A single nonnegative polynomial combines all the validity residuals.
-/
noncomputable section
namespace Stability.Reward.Tests
open Filter Topology Rates.Universal
variable {N H : ℕ}

abbrev State (n : ℕ) := Fin n → ℝ
abbrev Row (n : ℕ) := MvPolynomial (Fin n) ℚ

def eval (x : State N) := MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) x

structure Data (N H : ℕ) where
  base : Fin N → Row N
  program : Fin N → Row N
  number : Fin N → Row N
  test : Fin H → Row N
  residual : Fin H

namespace Data

def field (D : Data N H) (e n : ℝ) (x : State N) : State N := fun i =>
  eval x (D.base i) + e * eval x (D.program i) + n * eval x (D.number i)

def h (D : Data N H) (x : State N) : State H := fun i => eval x (D.test i)

def Valid (D : Data N H) (x : ℝ → State N) := ∀ t, D.h (x t) D.residual = 0

def Solves (D : Data N H) (e j : ℕ) (x : ℝ → State N) :=
  IsIntegralCurve x (fun _ y => D.field e (j+1) y)

def Sound (D : Data N H) : Prop :=
  ∀ (e j : ℕ) (x : ℝ → State N), D.Solves e j x → HGAS.ForwardRecurrentAt x 0 →
    D.Valid x → ∀ μ : ℝ, 1 ≤ μ →
    (∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      T⁻¹ * (∫ t in (0:ℝ)..T, Real.sqrt (HGAS.normSq (x t)) ^ μ) ≤ B) →
    (∀ i, Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0:ℝ)..T, D.h (x t) i) atTop (𝓝 0)) →
    ¬ U e j

def Witnesses (D : Data N H) (M : ℚ) (K : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ (e j : ℕ), ¬ U e j → ∃ (x : ℝ → State N) (A : ℝ → State H),
    D.Solves e j x ∧ D.Valid x ∧
    ∀ t, HGAS.normSq (x t) ≤ (M : ℝ) ∧
      Real.sqrt (HGAS.normSq (A t)) ≤ (K e : ℝ) * 2 ^ (L*(j+1)) ∧
      HasDerivAt A (D.h (x t)) t

def Clock (D : Data N H) (p : ℕ) (i k : Fin N) : Prop :=
  ∀ (e j : ℕ) (x : ℝ → State N), D.Solves e j x → HGAS.ForwardRecurrentAt x 0 →
    D.Valid x → ∃ ω : ℝ, ω ^ 2 = p ∧ ∀ t,
      x t i ^ 2 + x t k ^ 2 = 1 ∧
      HasDerivAt (fun s => x s i) (-(ω * x t k)) t ∧
      HasDerivAt (fun s => x s k) (ω * x t i) t

structure Specification (D : Data N H) : Prop where
  nonnegative : ∀ x, 0 ≤ D.h x D.residual
  sound : D.Sound
  witnesses : ∃ (M : ℚ) (K : ℕ → ℕ) (L : ℕ), 1 ≤ M ∧ Primrec K ∧ (∀ e, 1 ≤ K e) ∧
    1 ≤ L ∧ D.Witnesses M K L
  clock : ∃ p i k, Nat.Prime p ∧ D.Clock p i k

end Data

end Stability.Reward.Tests
