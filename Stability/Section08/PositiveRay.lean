import Stability.Section08.Clock

/-! # Removing an increasing positive time multiplier

The last coordinate bounds the clock speed below by its initial
value. Extending that speed constantly to negative times makes the
inverse differentiable at zero. The trajectory itself is used only
at forward times. -/
noncomputable section
namespace Stability.Uniform
open Plane Filter Set MeasureTheory

variable {E : Type*} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ}

theorem ray_mono (hV : ∀ y, 0 ≤ V y)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (V (x t)) t) :
    MonotoneOn z (Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => V (x t)) (convex_Ici _)
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hz t (interior_subset ht)).hasDerivWithinAt) (fun t _ => hV (x t))

theorem ray_nonneg (hV : ∀ y, 0 ≤ V y) (hp : 0 < z 0)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (V (x t)) t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ z t :=
  fun _ ht => hp.le.trans (ray_mono hV hz (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

theorem positive_ray (hV : ∀ y, 0 ≤ V y) (hp : 0 < z 0)
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivAt z (V (x t)) t) :
    ∃ γ : ℝ → E, ODE.Solves f (x 0) γ ∧ ∀ T : ℝ, 0 ≤ T →
      ∃ t : ℝ, 0 ≤ t ∧ x t = γ T ∧ (∫ s in (0:ℝ)..t, z s) = T := by
  let c (t : ℝ) := z (max t 0)
  have hzc : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hc : Continuous c := hzc.comp_continuous (continuous_id.max continuous_const)
    (fun s => mem_Ici.mpr (le_max_right s _))
  have hl (t : ℝ) : z 0 ≤ c t :=
    ray_mono hV hz (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right t 0)) (le_max_right t 0)
  have hpos (t : ℝ) : 0 < c t := hp.trans_le (hl t)
  have he (t : ℝ) (ht : 0 ≤ t) : c t = z t := by simp [c, max_eq_left ht]
  have hs (T : ℝ) (hT : 0 ≤ T) : ∃ t, 0 ≤ t ∧ clock c t = T := by
    have hu := div_nonneg hT hp.le
    have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => z 0) hu
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun t _ => hl t)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hp.ne'] at hle
    have hcc : Continuous (clock c) :=
      continuous_iff_continuousAt.mpr fun t => (clock_deriv hc t).continuousAt
    have hmem : T ∈ Icc (clock c 0) (clock c (T / z 0)) := by
      rw [clock_zero]
      exact ⟨hT, hle⟩
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc hu hcc.continuousOn hmem
    exact ⟨t, ht.1, ht'⟩
  let τ := Function.invFun (clock c)
  have hτ : Function.LeftInverse τ (clock c) :=
    Function.leftInverse_invFun (clock_mono hc hpos).injective
  have hτ₀ : τ 0 = 0 := by simpa using hτ 0
  refine ⟨x ∘ τ, ⟨by simp [hτ₀], ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := hs T hT
    have hd : HasStrictDerivAt (clock c) (c t) t :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (Eventually.of_forall (clock_deriv hc)) hc.continuousAt
    have hi := (hd.to_local_left_inverse (hpos t).ne' (Eventually.of_forall hτ)).hasDerivAt
    have hu : HasDerivAt x (c t • f (x t)) t := by rw [he t ht]; exact hx t ht
    have hv := hu.scomp_of_eq (clock c t) hi (hτ t).symm
    rw [inv_smul_smul₀ (hpos t).ne'] at hv
    change HasDerivWithinAt (x ∘ τ) (f (x (τ (clock c t)))) (Ici 0) (clock c t)
    rw [hτ t]
    exact hv.hasDerivWithinAt
  · intro T hT
    obtain ⟨t, ht, rfl⟩ := hs T hT
    refine ⟨t, ht, congrArg x (hτ t).symm, ?_⟩
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht]
    exact fun s hs => (he s hs.1).symm

end Stability.Uniform
