import Stability.Section08.Hyperplane

/-! # The scalar ratio estimates along solutions of the base equations -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

namespace Base
variable {v : ℝ → Base k}

def yCoeff (x : Base k) (i : Fin k) := (star (x.2.1 i))^2
def zCoeff (x : Base k) := x.1^2/2
def quotient (v : ℝ → Base k) (i : Fin k) (t : ℝ) := (v t).2.2.1 i / (v t).2.2.2

theorem coeff_bounds {x : Base k} (hs : energy x ≤ 1) :
    (∀ i, ‖yCoeff x i‖ ≤ 1) ∧ ‖zCoeff x‖ ≤ 1/2 := by
  obtain ⟨ha,_,hx⟩ := pieces x hs
  constructor
  · intro i
    rw [yCoeff,norm_pow,norm_star]
    exact hx i
  rw [zCoeff,norm_div,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact div_le_div_of_nonneg_right ha (by norm_num)

namespace Orbit
variable (h : Orbit D P v)
include h

theorem observe_eq (ha : 0 < alpha (v 0)) (i : Fin k) :
    observe (yCoeff (v 0) i) (zCoeff (v 0)) (alpha (v 0)) (freq (v 0) i) =
      fun t => input (v t) i :=
  funext fun t => (rotate_observe (h.y i) h.z ha t).symm

theorem output_identity (hs : energy (v 0) ≤ 1) (hw : (v 0).2.2.2 ≠ 0) (t : ℝ) :
    output D (v t) = alpha (v 0)^(2*D)*B (v 0)^2/(1 + ∑ i, quotient v i t ^ 2) := by
  rw [← h.alpha_eq t,← h.B_eq t]
  exact output_eq (u := (v t).2.2.1) rfl (mt (h.w_zero_iff hs t).mp hw)

theorem ratios (hd : 1 ≤ D) (hp : P.totalDegree ≤ D) (hs : energy (v 0) ≤ 1)
    (ha : 0 < alpha (v 0)) (hw : (v 0).2.2.2 ≠ 0) (i : Fin k) :
    Ratio (alpha (v 0)) (B (v 0)) (alpha (v 0)^D * MvPolynomial.aeval (freq (v 0)) P) D
      (observe (yCoeff (v 0) i) (zCoeff (v 0)) (alpha (v 0)) (freq (v 0) i))
      (quotient v i) (fun t => output D (v t)) := by
  have hne (t : ℝ) := mt (h.w_zero_iff hs t).mp hw
  rw [h.observe_eq ha i]
  have hb : 0 < B (v 0) := by unfold B; positivity
  refine ⟨ha,(pieces _ hs).1,hb,(pieces _ hs).2.1,hd,h.input_cont hs i,h.output_cont,
    fun t => output_nonneg _ _,fun t => ?_,fun t => ?_⟩
  · rw [← h.alpha_eq t,← h.B_eq t]
    exact output_le (u := (v t).2.2.1) (pow_nonneg (alpha_nonneg _) _) rfl (hne t) i
  have hr := ratio_deriv (h.u i t) (h.w t) (hne t)
  rw [force,h.alpha_eq,h.X_eq,h.B_eq,homogeneousValue_eq hp ha] at hr
  exact hr

end Orbit
end Base
end Stability.Uniform
