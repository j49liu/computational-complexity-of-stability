import Stability.AppendixC.SlitGrowth

/-! A positive bounded time multiplier defines an increasing
bijection of the time axes. The extension to negative arguments
lets the inverse derivative at time zero be a two-sided derivative. -/
noncomputable section
namespace Stability.Slit
open Filter Topology Set MeasureTheory intervalIntegral

theorem time_change {m : ℝ → ℝ} (hc : ContinuousOn m (Ici 0))
    (hp : ∀ t, 0 ≤ t → 0 < m t) {M : ℝ} (hb : ∀ t, 0 ≤ t → m t ≤ M) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ t, 0 ≤ t → HasDerivAt τ (m (τ t)) t := by
  have hm := (hp _ le_rfl).trans_le (hb _ le_rfl)
  let g (t : ℝ) := (m (max t 0))⁻¹
  have hg : Continuous g :=
    (hc.comp_continuous (continuous_id.max continuous_const) (fun s =>
      mem_Ici.mpr (le_max_right s _))).inv₀ fun s => (hp _ (le_max_right s _)).ne'
  have hh (t : ℝ) : M⁻¹ ≤ g t :=
    (inv_le_inv₀ hm (hp _ (le_max_right t 0))).mpr (hb _ (le_max_right t 0))
  let f (t : ℝ) := ∫ s in (0:ℝ)..t, g s
  have h₀ : f 0 = 0 := by simp [f]
  have hd (t : ℝ) : HasDerivAt f (g t) t :=
    integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hs : StrictMono f :=
    strictMono_of_deriv_pos fun t => by rw [(hd _).deriv]; exact (inv_pos.mpr hm).trans_le (hh t)
  have hu : Monotone (fun t => f t - t*M⁻¹) := by
    have H (t : ℝ) : HasDerivAt (fun t => f t - t*M⁻¹) (g t - M⁻¹) t := by
      simpa using! (hd t).fun_sub ((hasDerivAt_id' t).mul_const M⁻¹)
    exact monotone_of_deriv_nonneg (fun x => (H x).differentiableAt)
      (fun x => by rw [(H x).deriv]; exact sub_nonneg.mpr (hh x))
  have h₁ : Tendsto f atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const (inv_pos.mpr hm))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [h₀,sub_nonneg] using hu ht
  have h₂ : Tendsto f atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.atBot_mul_const (inv_pos.mpr hm))
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    simpa [h₀,sub_nonpos] using hu ht
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let E := hs.orderIsoOfSurjective f (hf.surjective h₁ h₂)
  have he : E.symm 0 = 0 := E.symm_apply_eq.mpr h₀.symm
  refine ⟨E.symm,he,fun t ht => ?_⟩
  have hpos : 0 ≤ E.symm t := he ▸ E.symm.monotone ht
  have H := HasDerivAt.of_local_left_inverse (g := E.symm) E.symm.continuous.continuousAt
    (hd (E.symm t)) ((inv_pos.mpr hm).trans_le (hh _)).ne'
    (Eventually.of_forall E.apply_symm_apply)
  simpa [g,max_eq_left hpos] using H

end Stability.Slit
