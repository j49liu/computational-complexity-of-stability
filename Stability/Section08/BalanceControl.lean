import Stability.Section08.BalanceEstimate

/-! # From an integral bound on finite arcs to both stability tests -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ} {a b : ℝ}

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Energy f V} {L : ℝ}
open Real

theorem Energy.Allowance.controlled (h : H.Allowance L)
    (hf : LocallyLipschitz f) (hz : f 0 = 0) (hc : Continuous V) (hp : ∀ y, 0 ≤ V y) :
    Controlled f V := by
  have small (ε : ℝ) (he : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ p, ‖p‖ < δ → exp L * H.Q p < ε^2 / 2 := by
    have hs : Continuous (fun p => exp L * H.Q p) := continuous_const.mul H.smooth.continuous
    have ht : ∀ᶠ p in 𝓝 0, exp L * H.Q p < ε^2 / 2 :=
      hs.continuousAt.eventually (gt_mem_nhds (by simp [H.zero]; positivity))
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp ht
    exact ⟨δ,hδ,fun p hp => hb (by rwa [dist_zero_right])⟩
  have hs : ODE.LS f := by
    apply (arc_stability hf hz).mpr
    intro ε he
    obtain ⟨δ,hδ,hb⟩ := small ε he
    refine ⟨δ,hδ,fun v T ht hv hd => ?_⟩
    have hq := Energy.estimate h hc hp ht hd
    have hv' := hb _ hv
    have hi : 0 ≤ ∫ s in (0:ℝ)..T, V (v s) :=
      intervalIntegral.integral_nonneg ht (fun _ _ => hp _)
    nlinarith [H.lower (v T)]
  intro ε he
  obtain ⟨δ,hδ,hb⟩ := small ε he
  obtain ⟨η,hη,hu⟩ := hs ε he
  refine ⟨min δ η,lt_min hδ hη,fun p hpt => ?_⟩
  obtain ⟨hex,hb'⟩ := hu p (lt_min_iff.mp hpt).2
  obtain ⟨v,hv,hd⟩ := full_solution hf hz hex
  have hsol : ODE.Solves f p v := ⟨hv,fun t ht => (hd t ht).hasDerivWithinAt⟩
  refine ⟨v,hsol,fun T ht => ⟨hb' v hsol T ht,?_⟩⟩
  have hq := Energy.estimate h hc hp ht (x := v) (fun t h => hd t h.1)
  rw [hv] at hq
  linarith [hb _ (lt_min_iff.mp hpt).1,(sq_nonneg _).trans (H.lower (v T))]

end Stability.Uniform.Balance
