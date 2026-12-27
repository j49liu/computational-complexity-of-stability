import Stability.Section07.Reference
import Stability.Section07.Regions

/-! The unweighted network data. No test polynomials, degrees,
damping or angular exponents occur here. A graph reading only
records the locations and the displayed scales at the two sections. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Probe
open Sensor Transport

variable {K : ℝ}

structure Site (K : ℝ) where
  B : Constants K
  L : Probe
  D : Polynomial
  Y : Polynomial
  r : ℚ
  pos : 0 < (r:ℝ)
  width : B.w = 2 * Real.pi * (r:ℝ)
  R : Regions B.δ
  meets : ∀ a, 0 < a → ∃ u, Ray (L.Q a u)
  upward : ∀ a, 0 < a → ∀ u, Ray (L.Q a u) → 0 < readAt a u (diff L.F L.Y)
  away : ∀ a, 0 < a → ∀ u, Ray (L.Q a u) → u ∉ R.slab
  planeA : ∀ e, ∀ u ∈ R.A, readAt (val (Parameter.code B.m e)) u Y = 0
  planeB : ∀ e, ∀ u ∈ R.B, readAt (val (Parameter.code B.m e)) u Y = 0

namespace Site
variable (Z : Site K)

def param (e : ℕ) := val (Parameter.code Z.B.m e)

def passage (e j n : ℕ) (v : ℝ → U) (σ : ℝ → ℝ) (x y : ℝ) :=
  (∃ t ∈ Icc x y, v t ∈ Z.R.A ∧
    |readAt (Z.param e) (v t) Z.D / Angle.scale 1 (Z.B.frame e).R j - 1| < Z.B.δ/40) ∧
  ∃ u, σ x < u ∧ u < σ y ∧ ∀ t ∈ Icc x y,
    σ t = u → v t ∈ Z.R.B ∧
      |readAt (Z.param e) (v t) Z.D / Angle.scale 1 (Z.B.frame e).R (j+Z.B.T j n) - 1| < Z.B.δ/40

def run (e : ℕ) (v : ℝ → U) (σ φ : ℝ → ℝ) :=
  ∃ (j n : ℕ → ℕ),
    (∀ (i : ℕ) x y, Cut φ ((i+1:ℝ)*Z.B.w) x → Cut φ ((i+2:ℝ)*Z.B.w) y →
      Z.passage e (j i) (n i) v σ x y) ∧
    ((∀ i : ℕ, ∃ x, Cut φ ((i+1:ℝ)*Z.B.w) x) →
      ∀ j₀ n₀, (∀ᶠ i in atTop, j i = j₀ ∧ n i = n₀) → ¬ Rates.Universal.U j₀ n₀)

def turn (e : ℕ) (u : U) := (Z.r:ℝ) * readAt (Z.param e) u Z.L.g

def Decode := ∀ e (v : ℝ → U) (σ d φ : ℝ → ℝ), ContinuousOn v (Ici 0) →
    ContinuousOn σ (Ici 0) → ContinuousOn d (Ici 0) → ContinuousOn φ (Ici 0) →
    σ 0 = 0 → φ 0 ∈ Ico 0 Z.B.w → Starts (Z.L.Q (Z.param e) (v 0)) Z.r (φ 0) →
    (∀ t, 0 ≤ t → v t ∈ Z.R.N) →
    (∀ t, 0 ≤ t → v t ∉ Z.R.slab → 0 < d t) →
    (∀ t, 0 < t → HasDerivAt σ (d t) t) →
    (∀ t, 0 < t → HasDerivAt v (d t • field Z.L.G (Z.param e) (v t)) t) →
    (∀ t, 0 < t → HasDerivAt φ (d t * Z.turn e (v t)) t) →
    (∀ j : ℕ, ∀ t, 0 < t → φ t = j * Z.B.w → Ray (Z.L.Q (Z.param e) (v t)) ∧ 0 < d t) →
    Z.run e v σ φ

structure Execution (e n : ℕ) (M C : ℝ) (p : ℕ) where
  v : ℝ → U
  θ : ℝ → ℝ
  path : ∀ t, HasDerivAt v (field Z.L.G (Z.param e) (v t)) t
  angle : ∀ t, HasDerivAt θ (Z.turn e (v t)) t
  start : θ 0 ∈ Ioo 0 Z.B.w
  success : ∀ j : ℕ, ∀ t, θ t = j * Z.B.w → Ray (Z.L.Q (Z.param e) (v t))
  bounded : ∀ t, radius (embed (v t)) ≤ M
  first : ∀ t, pair (v t) (sensor Z.D Z.Y (Z.param e) (v t) (Z.param e)) ∈ Z.R.first
  second : ∀ t s, 0 < s → |s / (Z.B.frame e).S.q n - 1| < Z.B.δ/2 →
    pair (v t) (sensor Z.D Z.Y (Z.param e) (v t) s) ∈ Z.R.second
  duration : ∀ (j : ℕ) (x y : ℝ), θ x ∈ Icc (j*Z.B.w) ((j+1:ℝ)*Z.B.w) →
    θ y ∈ Icc (j*Z.B.w) ((j+1:ℝ)*Z.B.w) → y - x ≤ C * ((Z.B.T e n:ℝ)+1)^p

def Lifts := ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∃ p : ℕ, ∀ e n, ¬ Rates.Universal.U e n →
  Nonempty (Z.Execution e n M C p)

end Site
end Probe
end Stability.Radial.Lift
