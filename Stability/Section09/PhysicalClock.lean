import Stability.Section09.Radius

/-! # Inverting the physical clock along the nonzero trajectory -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS
variable {q C : ℝ} {H R s : ℝ → ℝ}

theorem Track.inverse_clock (h : Track q C H R s) (m : ℕ) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧
      (∀ t, 0 ≤ t → HasDerivAt τ (s (τ t)^m) t) ∧
      ∀ t, 0 ≤ t → τ (Track.clock m s t) = t := by
  let w := fun t => (s (max t 0)^m)⁻¹
  have hp (t : ℝ) : 0 < s (max t 0) := h.pos (le_max_right _ _)
  have hc : Continuous w :=
    ((h.continuous.comp_continuous (continuous_id.max continuous_const)
      (fun t => mem_Ici.mpr (le_max_right t 0))).pow m).inv₀ (fun t => pow_ne_zero m (hp t).ne')
  have hb : 0 < ((4*C^2*s 0)^m)⁻¹ := by
    have hs := h.initial
    have hd : 0 < C := by linarith [h.size]
    positivity
  have hw (t : ℝ) : ((4*C^2*s 0)^m)⁻¹ ≤ w t :=
    inv_anti₀ (pow_pos (hp t) m) (pow_le_pow_left₀ (hp t).le (h.gain (le_max_right t 0)) m)
  let B := positiveIntegralClock_of_uniformLowerBound hc hb hw
  refine ⟨B.orderIso.symm,B.symm_zero,B.orderIso.symm.strictMono,?_,?_⟩
  · intro t ht
    have ht' : 0 ≤ B.orderIso.symm t := B.symm_zero.symm.le.trans (B.orderIso.symm.monotone ht)
    apply (B.symm_hasDerivAt t).congr_deriv
    simp only [w,max_eq_left ht',inv_inv]
  · intro t ht
    have he : B.orderIso t = Track.clock m s t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro u hu
      simp [max_eq_left hu.1]
    rw [← he,B.orderIso.symm_apply_apply]

end Stability.Reward
