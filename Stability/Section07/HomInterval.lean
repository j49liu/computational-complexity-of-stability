import Stability.Section07.HomGain
import Stability.Section08.Clock
import Stability.Section02.Homogeneous

/-! Time change on a closed interval. Both endpoints retain their
two-sided derivatives, including when the interval is a singleton. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Plane Stability.Uniform Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x y : ℝ → E} {w : E →L[ℝ] ℝ} {k : ℕ} {K : ℝ}

theorem interval_clock {v : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : ContinuousOn v (Icc 0 c)) (hp : ∀ t ∈ Icc 0 c, 0 < v t)
    (hd : ∀ t ∈ Icc 0 c, HasDerivAt x (v t • F (x t)) t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ z, LocalFlow.Arc F (x 0) D z ∧ z D = x c := by
  let p (t : ℝ) := min (max 0 t) c
  have hm (t : ℝ) : p t ∈ Icc 0 c := ⟨le_min (le_max_left ..) hc,min_le_right ..⟩
  have hu : Continuous (v ∘ p) := hv.comp_continuous (by unfold p; fun_prop) hm
  have hpos (t) := hp _ (hm t)
  let T := clock (v ∘ p)
  have mono : StrictMono T := clock_mono hu hpos
  let τ := Function.invFun T
  have inv : Function.LeftInverse τ T := Function.leftInverse_invFun mono.injective
  have hz : T 0 = 0 := clock_zero _
  refine ⟨T c,hz.symm.trans_le (mono.monotone hc),x ∘ τ,
    ⟨congrArg x (show τ 0 = 0 by simpa only [hz] using inv 0),?_⟩,congrArg x (inv c)⟩
  rw [uIcc_of_le (hz.symm.trans_le (mono.monotone hc))]
  have hT : Continuous T :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv hu t).continuousAt
  intro s hs
  obtain ⟨t,ht,rfl⟩ := intermediate_value_Icc hc hT.continuousOn
    (show s ∈ Icc (T 0) (T c) by rwa [hz])
  have ht' : HasStrictDerivAt T (v (p t)) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall (clock_deriv hu)) hu.continuousAt
  have hi := (ht'.to_local_left_inverse (hpos t).ne' (Eventually.of_forall inv)).hasDerivAt
  rw [Function.comp_apply,inv t]
  rw [show p t = t by simp [p,max_eq_right ht.1,min_eq_left ht.2]] at hi
  simpa only [inv_smul_smul₀ (hp t ht).ne'] using
    (hd t ht).scomp_of_eq (T t) hi (inv t).symm

end Stability.Homogeneous

