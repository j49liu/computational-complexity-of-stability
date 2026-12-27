import Plane.MeshODE

/-! Finite Euler tests for Corollary C.5. The time horizon is m+1.
Every positive return time has a multiple at least one, so the lower
time endpoint can stay fixed while the spatial annuli grow. -/
namespace Stability.Period
open Plane Euler
variable {E : Type} [NormedAddCommGroup E]

def Gap (g : Grid E) := REPred (fun z : ℕ × ℕ × ℕ × ℕ =>
    (z.2.2.1:ℝ)/z.2.2.2 < ‖g.pt z.1 - g.pt z.2.1‖)

def Check (g : Grid E) (p : Routines) (e j m : ℕ) : Prop :=
  ∃ R M d : ℕ, p.bound e (R+1) M ∧ 0 < d ∧ 4*M ≤ d ∧ 4*B M (m+1) ≤ d ∧
    ∀ i < g.count 1 (j+1) d,
      ‖g.pt (g.net 1 (j+1) d i)‖ + (1:ℝ)/d < (1:ℝ)/(m+1) ∨
      ∀ l < m*d+1, ∃ k, Trial g p e (R+1) d (d+l) (g.net 1 (j+1) d i) k ∧
        ((B M (m+1)+M+1:ℕ):ℝ)/d < ‖g.pt k - g.pt (g.net 1 (j+1) d i)‖

def Excludes (f : Evolution E) (j m : ℕ) :=
  ∀ x : E, (1:ℝ)/(m+1) ≤ ‖x‖ → ‖x‖ ≤ (1:ℝ)/(j+1) →
    ∀ t ∈ Set.Icc (1:ℝ) (m+1), f.run x t ≠ x

end Stability.Period
