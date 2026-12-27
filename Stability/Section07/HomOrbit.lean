import Stability.Section07.HomReverseBounds
import Stability.Section08.TensorClock
import Stability.Section02.Homogeneous

/-! Two-sided angular time and the physical clock. A lower bound on
the norm of the unit vectors accommodates the product maximum norm. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real

open Plane Stability.Uniform Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x y : ℝ → E} {w : E →L[ℝ] ℝ} {k : ℕ} {K : ℝ}

structure Orbit (F : E → E) (K : ℝ) (u : E) (y : ℝ → E) (B : ℝ → ℝ) : Prop where
  start : exp (B 0) • y 0 = u
  lower : ∀ t, K ≤ ‖y t‖
  upper : ∀ t, ‖y t‖ ≤ 1
  tangent : ∀ t, ∃ b : ℝ, HasDerivAt B b t ∧ HasDerivAt y (F (y t) - b • y t) t

namespace Orbit
variable {u : E} {B : ℝ → ℝ} (p : Orbit F K u y B)

include p
theorem transport (hom : Homogeneous (k+1) F) (t : ℝ) :
    HasDerivAt (fun s => exp (B s) • y s)
      ((exp (B t)^k)⁻¹ • F (exp (B t) • y t)) t := by
  obtain ⟨b,hB,hy⟩ := p.tangent t
  rw [hom,smul_smul,pow_succ,inv_mul_cancel_left₀ (pow_ne_zero _ (exp_pos _).ne')]
  convert hB.exp.fun_smul hy using 1
  module

theorem physical (hom : Homogeneous (k+1) F) {C : ℝ} (hb : ∀ t, |B t - B 0| ≤ C) :
    ∃ z, FullOrbit F u z ∧ ∀ s, ∃ t, z s = exp (B t) • y t := by
  have cont : Continuous B := continuous_iff_continuousAt.mpr fun t =>
    (p.tangent t).choose_spec.1.continuousAt
  let r (t) := (exp (B t)^k)⁻¹
  have hr : Continuous r := (cont.rexp.pow k).inv₀ (fun _ => pow_ne_zero _ (exp_pos _).ne')
  have hp (t) : 0 < r t := by unfold r; positivity
  obtain ⟨z,hz⟩ := clock_curve hr hp (p.transport hom)
  have onto : Function.Surjective (clock r) := by
    refine Tensor.clock_onto hr (show 0 < (exp (C + B 0)^k)⁻¹ by positivity) (fun t => ?_)
    unfold r
    gcongr
    linarith [(abs_le.mp (hb t)).2]
  refine ⟨z,⟨by simpa [p.start] using (hz 0).1,fun s => ?_⟩,fun s => ?_⟩
  · obtain ⟨t,rfl⟩ := onto s
    rw [(hz t).1]
    exact (hz t).2
  obtain ⟨t,rfl⟩ := onto s
  exact ⟨t,(hz t).1⟩
end Orbit

end Stability.Homogeneous
