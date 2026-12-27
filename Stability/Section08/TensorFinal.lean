import Stability.Section08.TensorReduction
import Stability.Section08.TensorPaths
import Stability.Section08.TensorFactors

/-! # Theorem 8.2. Homogeneous Lyapunov stability from degree three

The tensor construction gives a cubic field together with a quartic
loss. The scalar clock uses both lists to give the quartic field.
Even increments in degree and padding give all remaining cases. -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace BaseFlow
open Direction Base
variable {D : ℕ} {P : MvPolynomial (Fin k) ℤ} {q : ℝ → Direction k} {j : Fin k}
  {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

def sphere (h : Family D F Q) (hj : Positive.Entries j F) : Sphere (3*k+3+2) (Index k) where
  T e := velocity D (F e)
  R := reward D j
  factors _ x := root D j ((frame k).symm x)
  tform := velocity_form h
  todd e := velocity_odd D (F e) j
  fform i := as_rat (root_form D j i)
  fodd _ x := by rw [map_neg,root_odd]
  squares _ x := sq_root D j ((frame k).symm x)
  through e := through D (F e) j
  finite e he := finite ((growth_iff (D := D) (by have := h.fixed; omega)
    (fun i => (h.degree i).le) hj e).mpr he)
  infinite e he := infinite (mt (growth_iff (D := D) (by have := h.fixed; omega)
    (fun i => (h.degree i).le) hj e).mp he)

theorem source : ∃ n, Balance.Source n := by
  obtain ⟨k,D,j,F,Q,_,hd,he,_,hj⟩ := Positive.polynomial
  have h : Direction.Family (max D Q.totalDegree+1) F Q :=
    ⟨Nat.lt_succ_of_le (le_max_right _ _),
      fun e => Nat.lt_succ_of_le ((hd e).trans (le_max_left _ _)),he⟩
  exact (sphere h hj).source (by omega)

end BaseFlow

end Stability.Uniform.Tensor

namespace Stability.Uniform
open Plane

/-- Theorem 8.2. The lower dimension bound is independent of the degree.
As elsewhere, the physical dimension of a list indexed by n is n+2. -/
theorem homogeneous_ls :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ d ≥ 3,
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨n,h⟩ := Tensor.BaseFlow.source
  exact ⟨n+2,h.classification⟩

end Stability.Uniform
