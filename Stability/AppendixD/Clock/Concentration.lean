import Stability.AppendixD.Clock.Density
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Magnitude and direction of the common positive moment -/

noncomputable section
namespace Stability.Isolation.Clock
open Set MeasureTheory Real Filter

private theorem core_mass_upper {N : ℝ} (hN : 0 < N) : (∫ u in core, density N u) ≤ π := by
  apply le_trans (setIntegral_mono_set (density_integrable hN)
    (ae_of_all _ (density_nonneg hN)) (ae_of_all _ fun _ h => core_positive h))
  rw [density_total hN]
  exact sub_le_self _ (arctan_nonneg.mpr (by positivity))

private theorem oscillation_error {N k : ℝ} (hN : 0 < N) (hk : |k| ≤ 2) :
    ‖(N:ℂ) * coeff N k - ↑(∫ u in core, density N u) * osc k 2‖ ≤
      π + (4/N - ∫ u in core, density N u) := by
  let g (u : ℝ) := sample (density N) ripple k u
  let z := core.indicator (fun u => (density N u:ℂ) * osc k 2)
  let e := core.indicator (fun u => 4/N - density N u)
  have hs : MeasurableSet core := measurableSet_Ioc
  have hi := density_integrable hN
  have hg : IntegrableOn g (Ioi 0) := by
    apply hi.mono'
    · apply Measurable.aestronglyMeasurable
      have := density_cont N
      unfold g sample ripple osc
      fun_prop
    exact ae_of_all _ fun u => (density_sample_norm hN _ _ _).le
  have hz : IntegrableOn z (Ioi 0) :=
    ((hi.ofReal (𝕜 := ℂ)).mul_const _).indicator hs
  have he : IntegrableOn e (Ioi 0) := by
    apply Integrable.integrableOn
    rw [integrable_indicator_iff hs]
    exact ((continuous_const.sub (density_cont N)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hz' : (∫ u in Ioi (0:ℝ), z u) = ↑(∫ u in core, density N u) * osc k 2 := by
    unfold z
    rw [setIntegral_indicator hs,inter_eq_self_of_subset_right core_positive,
      integral_mul_const,integral_complex_ofReal]
  have he' : (∫ u in Ioi (0:ℝ), e u) = 4/N - ∫ u in core, density N u := by
    have h₁ : IntegrableOn (fun _ => 4/N) core :=
      (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    unfold e
    rw [setIntegral_indicator hs,inter_eq_self_of_subset_right core_positive,
      integral_sub h₁ (hi.mono_set core_positive),setIntegral_const,core,Real.volume_real_Ioc]
    norm_num
  rw [coeff_scaled,← hz',← integral_sub hg hz]
  apply le_trans (norm_integral_le_integral_norm _)
  apply le_trans (setIntegral_mono_on (hg.sub hz).norm (hi.add he) measurableSet_Ioi _)
  · simp only [Pi.add_apply]
    rw [integral_add hi he,he',density_total hN]
    exact add_le_add (sub_le_self _ (arctan_nonneg.mpr (by positivity))) le_rfl
  intro u _
  change ‖g u - z u‖ ≤ density N u + e u
  unfold g z e
  by_cases hu : u ∈ core
  · rw [indicator_of_mem hu,indicator_of_mem hu,add_sub_cancel,sample,← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg hN u)]
    exact center_error hN hk hu
  rw [indicator_of_notMem hu,indicator_of_notMem hu,sub_zero,add_zero,density_sample_norm hN]

theorem coeff_close {N k : ℝ} (hN : 0 < N) (hk : |k| ≤ 2) :
    ‖(N:ℂ) * coeff N k - (π:ℂ) * osc k 2‖ ≤ 12/N := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _
    (↑(∫ u in core, density N u) * osc k 2) _)
  apply le_trans (add_le_add (oscillation_error hN hk) le_rfl)
  rw [← sub_mul,norm_mul,osc_norm,mul_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (core_mass_upper hN))]
  rw [show 12/N = 3*(4/N) by ring]
  linarith [density_center hN]

theorem million_close {k : ℝ} (hk : |k| ≤ 2) :
    ‖(10^6:ℂ) * coeff (10^6) k - (π:ℂ) * osc k 2‖ < 1/100 := by
  have h := coeff_close (by norm_num : (0:ℝ) < 10^6) hk
  push_cast at h
  exact lt_of_le_of_lt h (by norm_num)

end Stability.Isolation.Clock
