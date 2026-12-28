import Stability.AppendixD.Clock.Averages
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The common integral on positive arcs

We work with the density multiplied by N. The mass of the central
interval (1/2, 3/2] differs from π by at most 4/N. On that interval
the quadratic stationary phase error cancels the square in the
denominator. -/

noncomputable section
namespace Stability.Isolation.Clock
open Set MeasureTheory Real Filter Topology

def kernel (N u : ℝ) := 1 / (1+N^2*(u-1)^2)

def density (N u : ℝ) := N * kernel N u

def cdf (N u : ℝ) := arctan (N*(u-1))

theorem density_cont (N : ℝ) : Continuous (density N) := by
  unfold density kernel
  fun_prop (disch := intros; positivity)

theorem density_nonneg {N : ℝ} (hN : 0 < N) (u : ℝ) : 0 ≤ density N u := by
  unfold density kernel
  positivity

theorem cdf_deriv (N u : ℝ) : HasDerivAt (cdf N) (density N u) u := by
  apply ((((hasDerivAt_id' u).sub_const 1).const_mul N).arctan).congr_deriv
  rw [density,kernel,mul_pow,mul_one,mul_comm]

theorem cdf_top {N : ℝ} (hN : 0 < N) : Tendsto (cdf N) atTop (𝓝 (π/2)) := by
  apply tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
  apply Tendsto.const_mul_atTop hN
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with t ht
  linarith

theorem density_integrable {N : ℝ} (hN : 0 < N) : IntegrableOn (density N) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => cdf_deriv N u)
    (fun u _ => density_nonneg hN u) (cdf_top hN)

theorem density_total {N : ℝ} (hN : 0 < N) :
    (∫ u in Ioi (0:ℝ), density N u) = π - arctan N⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => cdf_deriv N u)
    (fun u _ => density_nonneg hN u) (cdf_top hN),cdf,zero_sub,mul_neg_one,arctan_neg,
    arctan_inv_of_pos hN]
  ring

def core := Ioc (1/2:ℝ) (3/2)

theorem core_positive : core ⊆ Ioi (0:ℝ) :=
  fun _ h => lt_trans (by norm_num) h.1

theorem density_center {N : ℝ} (hN : 0 < N) :
    π - 4/N ≤ ∫ u in core, density N u := by
  rw [core,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 3/2),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => cdf_deriv N u)
      ((density_cont N).intervalIntegrable _ _)]
  unfold cdf
  rw [show N*(3/2-1) = N/2 by ring,show N*(1/2-1) = -(N/2) by ring,arctan_neg]
  have h := arctan_le_self (show 0 ≤ (N/2)⁻¹ by positivity)
  rw [arctan_inv_of_pos (by positivity : 0 < N/2),inv_div] at h
  rw [show 4/N = 2*(2/N) by ring]
  linarith

def ripple (u : ℝ) := u + 1/u

def coeff (N k : ℝ) := ∫ u in Ioi (0:ℝ), sample (kernel N) ripple k u

def coeffNeg (N k : ℝ) := ∫ u in Iio (0:ℝ), sample (kernel N) ripple k u

theorem coeff_scaled (N k : ℝ) :
    (N:ℂ) * coeff N k = ∫ u in Ioi (0:ℝ), sample (density N) ripple k u := by
  unfold coeff sample density
  rw [← integral_const_mul]
  simp only [Complex.ofReal_mul,mul_assoc]

theorem density_sample_norm {N : ℝ} (hN : 0 < N) (p : ℝ → ℝ) (k t : ℝ) :
    ‖sample (density N) p k t‖ = density N t := by
  rw [sample_norm,abs_of_nonneg (density_nonneg hN _)]

theorem coeff_bound {N : ℝ} (hN : 0 < N) (k : ℝ) :
    ‖coeff N k‖ ≤ π/N := by
  rw [le_div_iff₀' hN,← abs_of_pos hN,← Real.norm_eq_abs,← Complex.norm_real]
  conv_lhs => rhs; rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  rw [← norm_mul,coeff_scaled]
  apply le_trans (norm_integral_le_integral_norm _)
  simp_rw [density_sample_norm hN]
  rw [density_total hN]
  exact sub_le_self _ (arctan_nonneg.mpr (by positivity))

theorem center_error {N k : ℝ} (hN : 0 < N) (hk : |k| ≤ 2) {u : ℝ} (hu : u ∈ core) :
    density N u * ‖osc k (ripple u) - osc k 2‖ ≤ 4/N := by
  have hp : 1/2 < u := hu.1
  have hu' : 0 < u := by linarith
  have he : ripple u - 2 = (u-1)^2/u := by
    unfold ripple
    field_simp
    ring
  have h := osc_lip k (ripple u) 2
  rw [he,abs_of_nonneg (by positivity : 0 ≤ (u-1)^2/u)] at h
  apply le_trans (mul_le_mul_of_nonneg_left h (density_nonneg hN u))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hk (by positivity)) (density_nonneg hN u))
  unfold density kernel
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.le) (show 0 ≤ N^2*(u-1)^2 by positivity)]

end Stability.Isolation.Clock
