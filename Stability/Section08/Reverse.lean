import Stability.Section08.Paths
import Stability.Section08.Unit
import Stability.Section08.Radial

/-! # Stability in reverse time

The radial rate is nonnegative on every angular orbit. Hence the
time-reversed homogeneous field has nonincreasing radius. This is
the extra property needed to multiply the field by a frozen scalar. -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

open Plane

theorem rate_nonneg (D : ℕ) (j : Fin k) (x : Direction k) : 0 ≤ rate D j x :=
  mul_nonneg (mul_nonneg (mul_nonneg (X_nonneg _ _) (output_nonneg _ _))
    (sq_nonneg _)) (sq_nonneg _)

theorem rate_continuous (D : ℕ) (j : Fin k) : Continuous (rate D j) := by
  unfold rate X output alpha B
  fun_prop

theorem reverse_path (h : Path D P q) :
    Angular mass (-(tangent D P)) (fun t => q (-t)) := by
  refine ⟨fun t => h.unit (-t),fun t => ?_⟩
  simpa only [Function.comp_def,neg_smul,one_smul,Pi.neg_apply] using
    (h.flow (-t)).scomp t (hasDerivAt_id' t).neg

theorem reverse_ls {d : ℕ} {f : Direction k → Direction k}
    (hf : LocallyLipschitz f) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (he : ∀ x, mass x = 1 → f x = cleared D P j x) : ODE.LS (-f) := by
  have hh' : Homogeneous d (-f) := by
    intro c x
    simp only [Pi.neg_apply,hh c,smul_neg]
  have he' (x : Direction k) (hx : mass x = 1) :
      (-f) x = speed x • ((-tangent D P) x + (-rate D j) x • x) := by
    rw [Pi.neg_apply,he x hx,cleared,Pi.neg_apply,Pi.neg_apply,neg_smul,← neg_add,smul_neg]
  have hex (x : Direction k) (hx : mass x = 1) :
      ∃ q, Angular mass (-tangent D P) q ∧ q 0 = x := by
    obtain ⟨q,hq,hx'⟩ := path_exists D P hx
    exact ⟨_,reverse_path hq,by simpa using hx'⟩
  have hc (u : ℝ → Direction k) (hu : Angular mass (-tangent D P) u) :
      Continuous (fun t => (-rate D j) (u t)) :=
    (rate_continuous D j).neg.comp
      (continuous_iff_continuousAt.mpr (fun t => (hu.2 t).continuousAt))
  refine (radial_iff hf.neg hh' hd speed_cont (fun _ h => speed_bounds h) he'
    (unit_bounds k) scale hex hc).mpr ⟨0,fun u hu t ht => ?_⟩
  simp only [Pi.neg_apply,intervalIntegral.integral_neg,neg_nonpos]
  exact intervalIntegral.integral_nonneg ht fun s _ => rate_nonneg D j (u s)

end Direction
end Stability.Uniform
