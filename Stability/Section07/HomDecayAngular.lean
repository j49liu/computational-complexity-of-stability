import Stability.Section07.HomDecayGAS

/-! # Reconstruction from the angular equations of a homogeneous field

For degree k+1, the physical time multiplier at radius r is r to
the power −k. The radial and tangential derivatives combine to give
the full field after multiplying by this factor. -/

noncomputable section
namespace Stability.Homogeneous
open Plane Real Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} {k : ℕ}

theorem AngularPath.of_direction {x : E} {v : ℝ → E} {B b : ℝ → ℝ}
    (hom : ∀ r : ℝ, 0 < r → ∀ y, F (r • y) = r^(k+1) • F y)
    (hx : x ≠ 0) (hv : ‖x‖ • v 0 = x) (hb : B 0 = 0)
    (hang : ∀ t : ℝ, 0 ≤ t → ‖v t‖ = 1 ∧ HasDerivAt B (b t) t ∧
      HasDerivAt v (F (v t) - b t • v t) t) : AngularPath F x B k := by
  have hp := norm_pos_iff.mpr hx
  let r := fun t => ‖x‖ * exp (B t)
  refine ⟨(‖x‖^k)⁻¹,fun t => r t • v t,by positivity,by simp [r,hb,hv],?_⟩
  intro t ht
  obtain ⟨hu,hB,hv'⟩ := hang t ht
  have hr : 0 < r t := mul_pos hp (exp_pos _)
  have scale : (‖x‖^k)⁻¹ * exp (-(k:ℝ) * B t) * r t^(k+1) = r t := by
    rw [neg_mul,exp_neg,exp_nat_mul,← mul_inv,← mul_pow]
    change (r t ^ k)⁻¹ * r t ^ (k+1) = r t
    rw [pow_succ,inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]
  constructor
  · rw [norm_smul,hu,Real.norm_of_nonneg hr.le,mul_one]
  dsimp only
  rw [hom _ hr,smul_smul,scale]
  have hd : HasDerivAt r (r t * b t) t := by
    simpa only [r,mul_assoc] using hB.exp.const_mul ‖x‖
  convert hd.smul hv' using 1
  module

/-- On a finite-dimensional space the unit sphere is compact. The
angular equations, cocycle identity and one strict loss per direction
imply global asymptotic stability in physical time. -/
theorem gas_of_directional_loss [FiniteDimensional ℝ E]
    {φ : E → ℝ → E} {B b : E → ℝ → ℝ}
    (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hom : ∀ r : ℝ, 0 < r → ∀ y, F (r • y) = r^(k+1) • F y)
    (hc : ContinuousOn (fun z : E × ℝ => B z.1 z.2) (Metric.sphere 0 1 ×ˢ Ici 0))
    (ha : ∀ u, ‖u‖ = 1 → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B u (s+t) = B u s + B (φ u s) t)
    (h₀ : ∀ u, ‖u‖ = 1 → φ u 0 = u ∧ B u 0 = 0)
    (hang : ∀ u, ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t →
      ‖φ u t‖ = 1 ∧ HasDerivAt (B u) (b u t) t ∧
        HasDerivAt (φ u) (F (φ u t) - b u t • φ u t) t)
    (hn : ∀ u, ‖u‖ = 1 → ∃ t : ℝ, 0 < t ∧ B u t < 0) : ODE.GAS F := by
  have mem (u : E) : u ∈ Metric.sphere (0:E) 1 ↔ ‖u‖ = 1 := by simp
  refine gas_of_negative_gain (φ := φ) hf hz (Nat.cast_nonneg k) (isCompact_sphere _ _)
    (fun u hu t ht => (mem _).mpr (hang u ((mem _).mp hu) t ht).1) hc
    (fun u hu => ha u ((mem _).mp hu)) (fun u hu => hn u ((mem _).mp hu)) ?_
  intro x hx
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  obtain ⟨hv,hb⟩ := h₀ u hu
  exact ⟨u,(mem _).mpr hu,AngularPath.of_direction hom hx
    (by rw [hv]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x) hb (hang u hu)⟩

end Stability.Homogeneous
