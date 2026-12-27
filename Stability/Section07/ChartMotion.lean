import Stability.Section07.LiftStart

/-! Chart hypotheses in three dimensions. The squared radius is
an arbitrary continuous input with values in (0,1]. No derivative
estimate on this input enters the chart construction. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Filter Topology Set

namespace Patch
variable {J l : ℕ} (P : Patch J) {a : ℝ} {K : ℝ} {e : ℕ}

structure Orbit (a : ℝ) where
  v : ℝ → U
  s : ℝ → ℝ
  c : ℝ → ℝ
  path : ContinuousOn v (Ici 0)
  input : ContinuousOn s (Ici 0)
  band : ∀ t, 0 ≤ t → s t ∈ Ioc (0:ℝ) 1
  clock : ContinuousOn c (Ici 0)
  pos : ∀ t, 0 ≤ t → 0 < c t
  motion : ∀ j t, 0 < t →
    HasDerivAt (fun r => v r j) (c t * P.motion a (v t) (s t) j) t

namespace Orbit
variable {P} (O : P.Orbit a) (B : Frame e K)

def Turn (z : ℝ) (φ : ℝ → ℝ) :=
  φ 0 = z ∧ ContinuousOn φ (Ici 0) ∧
    ∀ t, 0 < t → HasDerivAt φ (O.c t * P.gain a (O.v t) (O.s t)) t

def Read (φ : ℝ → ℝ) :=
  ∃ (t : ℕ → ℝ) (j : ℕ → ℕ),
    (∀ (i : ℕ) x y, Cut φ ((i+1:ℝ)*B.w) x → Cut φ ((i+2:ℝ)*B.w) y →
      x ≤ t i ∧ t i ≤ y ∧ (i+1:ℝ)*B.w ≤ φ (t i) ∧ B.Reading (j i) (O.s (t i))) ∧
    ((∀ i : ℕ, ∃ x, Cut φ ((i+1:ℝ)*B.w) x) →
      ∀ n, (∀ᶠ i in atTop, j i = n) → ¬ Rates.Universal.U e n)

def Reports :=
  ∃ z ∈ Icc 0 B.w, ∀ φ, O.Turn z φ →
    O.Read B φ ∨ (z < B.w ∧ ∀ t, 0 < t → φ t = B.w → P.gain a (O.v t) (O.s t) < 0) ∨
      ∀ t, 0 ≤ t → P.gain a (O.v t) (O.s t) = 0

structure Passage (l : ℕ) (b : Budget) (n : ℕ) (φ σ : ℝ → ℝ) : Prop where
  crossing : ∀ j : ℕ, ∀ t, 0 < t → φ t = j * B.w → 0 < P.gain a (O.v t) (O.s t)
  cont : ContinuousOn σ (Ici 0)
  velocity : ∀ t, 0 < t → |O.s t / B.S.q n - 1| < B.δ/2 →
    b.u₀ ≤ delay l (O.v t) ∧ ∃ V Ψ d y : ℝ, 1 ≤ V ∧ 1 ≤ Ψ ∧
      HasDerivAt σ (O.c t * Barrier.denominator J B.a (O.s t) d y * V * Ψ) t
  duration : ∀ (j : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y →
    (∀ t ∈ Icc x y, φ t ∈ Icc (j*B.w) ((j+1:ℝ)*B.w)) →
    (∀ t ∈ Icc x y, |O.s t / B.S.q n - 1| < B.δ/2) →
    σ y - σ x ≤ b.duration (B.T n)

end Orbit

structure Routing (B : Constants K) (l : ℕ) (b : Budget) : Prop where
  reports : ∀ e (O : P.Orbit (val (Parameter.code B.m e))), O.Reports (B.frame e)
  selected : ∀ e n, ¬ Rates.Universal.U e n → ∃ v, ∃ z ∈ Ioo 0 B.w,
    ∀ O : P.Orbit (val (Parameter.code B.m e)), O.v 0 = v → O.s 0 = (B.frame e).S.q n →
      ∀ φ, O.Turn z φ → ∃ σ, O.Passage (B.frame e) l b n φ σ

end Patch
end Stability.Radial.Lift
