import Stability.Section08.Conservation

/-! # The invariant hyperplane of the base flow -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Base
variable {v : ℝ → Base k}

theorem output_nonneg (D : ℕ) (x : Base k) : 0 ≤ output D x :=
  mul_nonneg (mul_nonneg (pow_nonneg (alpha_nonneg x) _) (B_nonneg x)) (sq_nonneg _)

namespace Orbit
variable (h : Orbit D P v)
include h

theorem input_cont (hs : energy (v 0) ≤ 1) (i : Fin k) :
    Continuous (fun t => input (v t) i) :=
  rotate_continuous (h.y i) h.z (pieces _ hs).1

theorem force_cont (hs : energy (v 0) ≤ 1) (i : Fin k) :
    Continuous (fun t => force D P (v t) i) := by
  simp only [force,h.alpha_eq,h.X_eq,h.B_eq]
  exact (continuous_const.mul ((h.input_cont hs i).sub continuous_const)).sub continuous_const

theorem dot_cont (hs : energy (v 0) ≤ 1) :
    Continuous (fun t => dot D P (v t)) := by
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_iff_continuousAt.mpr (fun t => (h.u i t).continuousAt)).mul (h.force_cont hs i))

theorem w_cont : Continuous (fun t => (v t).2.2.2) :=
  continuous_iff_continuousAt.mpr fun t => (h.w t).continuousAt


theorem w_zero_iff (hs : energy (v 0) ≤ 1) (t : ℝ) :
    (v t).2.2.2 = 0 ↔ (v 0).2.2.2 = 0 := by
  let g (s : ℝ) := (v s).2.2.2 * dot D P (v s)
  have hc : Continuous g := h.w_cont.mul (h.dot_cont hs)
  let G (s : ℝ) := ∫ r in (0:ℝ)..s, g r
  have hd (s : ℝ) : HasDerivAt G (g s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (s : ℝ) : HasDerivAt (fun r => Real.exp (G r) * (v r).2.2.2) 0 s := by
    convert (hd s).exp.mul (h.w s) using 1
    dsimp [g]
    ring
  have hh := is_const_of_deriv_eq_zero (fun s => (he s).differentiableAt)
    (fun s => (he s).deriv) t 0
  simpa [Real.exp_ne_zero] using (congrArg (fun r : ℝ => r = 0) hh).to_iff

theorem output_cont : Continuous (fun t => output D (v t)) := by
  simp only [output,h.alpha_eq,h.B_eq]
  exact continuous_const.mul (h.w_cont.pow 2)

end Orbit
end Base
end Stability.Uniform
