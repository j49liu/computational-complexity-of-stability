import Stability.Section09.CapPath

/-! # The reward on a product of spheres -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

def payoff (c : ℝ) (Y : Cap ι) (U : Cap κ) :=
  4 / c * (U none + 2 * Y none ^ 2 - 1 - c/4)

def Interior (Y : Cap ι) (U : Cap κ) := Y none ≠ 0 ∧ 1 + U none ≠ 0

variable [Fintype ι] [Fintype κ] {c : ℝ}

theorem top_le_one {Y : Cap ι} (h : size Y = 1) : (Y none)^2 ≤ 1 :=
  (sq_le_size Y none).trans_eq h

theorem reward_interior (hc : 0 < c) {Y : Cap ι} {U : Cap κ}
    (hy : size Y = 1) (hu : size U = 1) (h : -1 < payoff c Y U) : Interior Y U := by
  have he : 0 < U none + 2 * Y none ^ 2 - 1 := by
    rw [payoff,div_mul_eq_mul_div,lt_div_iff₀ hc] at h
    linarith
  constructor
  · intro hz
    rw [hz] at he
    nlinarith [top_le_one hu]
  · intro hz
    linarith [top_le_one hy]

omit [Fintype ι] [Fintype κ] in
theorem reward_high (hc : 0 < c) {Y : Cap ι} {U : Cap κ}
    (hw : c ≤ Y none ^ 2) (hu : 1 - U none ≤ c/8) :
    4 ≤ payoff c Y U := by
  rw [payoff,div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith

namespace PairPath
variable {Y : ℝ → Cap ι} {U : ℝ → Cap κ}
  {P : ℝ → Vec ι} {g : ℝ → Vec κ} (h : PairPath Y U P g)
include h

theorem interior (hc : 0 < c) (h₀ : -1 < payoff c (Y 0) (U 0)) (t : ℝ) :
    Interior (Y t) (U t) := by
  have hi := reward_interior hc (h.base 0) (h.acc 0) h₀
  exact ⟨fun hz => hi.1 (h.equator hz 0),fun hz => hi.2 (h.pole hz 0)⟩

end PairPath

end Stability.Reward
