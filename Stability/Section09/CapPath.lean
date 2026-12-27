import Stability.Section09.CapProject
import Stability.Section09.SLL.HGAS.Dynamics.PositiveMeanTimeReparametrization

/-! # Invariance of the exceptional faces of both spheres -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS

theorem scalar_linear {f u : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ t, HasDerivAt u (f t * u t) t) (t s : ℝ) :
    u t = u s * Real.exp (integralClock f t - integralClock f s) := by
  have h (t : ℝ) : HasDerivAt (fun r => u r * Real.exp (-integralClock f r)) 0 t := by
    convert (hd t).mul (integralClock_hasDerivAt hc t).neg.exp using 1
    ring
  have he := is_const_of_deriv_eq_zero (fun r => (h r).differentiableAt)
    (fun r => (h r).deriv) t s
  simp only [Real.exp_neg,← div_eq_mul_inv] at he
  rw [Real.exp_sub,← mul_div_assoc,← div_mul_eq_mul_div]
  exact (div_eq_iff (Real.exp_ne_zero _)).mp he

variable [Fintype ι] [Fintype κ]

structure PairPath (Y : ℝ → Cap ι) (U : ℝ → Cap κ)
    (P : ℝ → Vec ι) (g : ℝ → Vec κ) : Prop where
  base : ∀ t, size (Y t) = 1
  acc : ∀ t, size (U t) = 1
  left : ∀ t, HasDerivAt Y (baseRate (Y t) (P t)) t
  right : ∀ t, HasDerivAt U (accRate (U t) (g t)) t
  field : Continuous P
  drift : Continuous g

namespace PairPath
variable {Y : ℝ → Cap ι} {U : ℝ → Cap κ}
  {P : ℝ → Vec ι} {g : ℝ → Vec κ} (h : PairPath Y U P g)
include h

theorem base_cont : Continuous Y :=
  continuous_iff_continuousAt.mpr fun t => (h.left t).continuousAt

theorem acc_cont : Continuous U :=
  continuous_iff_continuousAt.mpr fun t => (h.right t).continuousAt

theorem equator {s : ℝ} (hs : Y s none = 0) (t : ℝ) : Y t none = 0 := by
  let f := fun r => -Y r none * prod (body (Y r)) (P r)
  have hY := h.base_cont
  have hP := h.field
  have hc : Continuous f := by unfold f prod body; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun w => Y w none) (f r * Y r none) r := by
    apply (hasDerivAt_pi.mp (h.left r) none).congr_deriv
    rw [baseRate,top_cap]
    unfold f
    ring
  exact (scalar_linear hc hd t s).trans (by simp [hs])

theorem pole {s : ℝ} (hs : 1 + U s none = 0) (t : ℝ) : 1 + U t none = 0 := by
  let f := fun r => -prod (body (U r)) (g r)
  have hU := h.acc_cont
  have hg := h.drift
  have hc : Continuous f := by unfold f prod body; fun_prop
  have hd (r : ℝ) : HasDerivAt (fun w => 1 + U w none) (f r * (1 + U r none)) r := by
    apply ((hasDerivAt_pi.mp (h.right r) none).const_add 1).congr_deriv
    rw [accRate,top_cap]
    unfold f
    ring
  exact (scalar_linear hc hd t s).trans (by rw [hs,zero_mul])

end PairPath

end Stability.Reward

