import Stability.Section09.Extended
import Stability.Section09.RewardPeriod

/-! # Every selected affine trajectory is aperiodic -/
noncomputable section
namespace Stability.Reward
open Filter Topology Rates.Universal
namespace Tests.Data
variable {N H : ℕ} (D : Data N H)

theorem no_return (h : D.Specification) {e : ℕ} {a b : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 < b)
    {x : ℝ → Vec (Extra N)} (hx : ∀ t, HasDerivAt x (D.dynamics e a⁻¹ (x t)) t)
    (hr : HGAS.ForwardRecurrentAt x 0) (hv : ∀ t, D.residuals (x t) = 0)
    (ht : ∀ i, Select.MeanZero (fun t => D.output b (x t) i))
    {T : ℝ} (hT : 0 < T) (he : x T = x 0) : False := by
  obtain ⟨h₁,h₂⟩ := D.split_motion hx
  have hd t := (D.residuals_eq h _).mp (hv t)
  obtain ⟨j,hj,_⟩ := Select.force (one_le_inv₀ ha |>.mpr ha') hb h₂
    (fun t => (hd t).2) (fun i => ht (.inr i))
  rw [hj] at h₁
  obtain ⟨p,i,k,hp,hc⟩ := h.clock
  obtain ⟨ω,hω,hu⟩ := hc e j (fst ∘ x) h₁ (hr.map fst_continuous) (fun t => (hd t).1)
  have hi := hp.irrational_sqrt
  rw [← hω,Real.sqrt_sq_eq_abs] at hi
  have hirr : Irrational ω := by
    rcases le_total 0 ω with hw|hw
    · rwa [abs_of_nonneg hw] at hi
    · rw [abs_of_nonpos hw] at hi
      simpa using hi.neg
  let z := Select.X ∘ snd ∘ x
  have hrot : Rotation 1 (fun t => (z t).re) (fun t => (z t).im) := by
    have hdz : ∀ t, HasDerivAt z (Complex.I * z t) t := by
      simpa only [Select.rotating,Complex.ofReal_one,one_mul] using (Select.to_motion h₂).dx
    refine ⟨?_,fun t _ => ?_,fun t _ => ?_⟩
    · have hz : ‖z 0‖ = 1 := ((Select.residual_eq _).mp (hd 0).2).1
      rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
    · simpa [Complex.I_mul_re] using (Select.re_deriv (hdz t)).hasDerivWithinAt (s := Set.Ici 0)
    · simpa [Complex.I_mul_im] using (Select.im_deriv (hdz t)).hasDerivWithinAt (s := Set.Ici 0)
  have hold : Rotation ω (fun t => fst (x t) i) (fun t => fst (x t) k) :=
    ⟨(hu _).1,fun t _ => (hu t).2.1.hasDerivWithinAt,fun t _ => (hu t).2.2.hasDerivWithinAt⟩
  apply incompatible hirr hrot hold hT <;> simp only [z,Function.comp_apply,he]

end Tests.Data
end Stability.Reward
