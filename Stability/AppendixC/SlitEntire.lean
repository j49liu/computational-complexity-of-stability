import Stability.AppendixC.SlitInterpolation

/-! # Entire interpolation and the values of the contour integral -/

noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset
open scoped NNReal

theorem majorant {a : ℕ → ℚ} (ha : ∀ m, |a m| ≤ cap m) (m : ℕ)
    {R : ℝ} (hr : 0 ≤ R) :
    ‖(a m : ℂ)‖ * R^m ≤ R^m / m.factorial / 3 := by
  have h : |(a m : ℝ)| ≤ 1 / (3 * m.factorial) := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr (ha m)
    simpa [cap] using hcast
  rw [Complex.norm_ratCast]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hr m)).trans_eq ?_
  ring

theorem realize {a : ℕ → ℚ} (ha : ∀ m, |a m| ≤ cap m) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      (∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) ∧
      (∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z)) ∧
      Summable (fun m => ‖(a m : ℂ)‖) := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun m => (a m : ℂ))
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro R
    apply p.le_radius_of_summable
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      ((NormedSpace.expSeries_div_hasSum_exp (R:ℝ)).div_const 3).summable
    intro m
    rw [show ‖p m‖ = ‖(a m : ℂ)‖ from FormalMultilinearSeries.ofScalars_norm ..]
    exact majorant ha m R.coe_nonneg
  have hh := (p.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)).analyticOnNhd
  rw [hr,Metric.eball_top] at hh
  have hz (z : ℂ) : z ∈ Metric.eball (0:ℂ) p.radius := by simp [hr]
  have hs (z : ℂ) : HasSum (fun m => (a m : ℂ) * z^m) (p.sum z) := by
    simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using p.hasSum (hz z)
  have hsn (z : ℂ) : Summable (fun m => ‖(a m : ℂ) * z^m‖) := by
    simpa only [p,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul] using
      p.summable_norm_apply (hz z)
  refine ⟨p.sum,hh,?_,hs,by simpa using hsn 1⟩
  intro z h
  have he := ((NormedSpace.expSeries_div_hasSum_exp ‖z‖).div_const 3)
  rw [← Real.exp_eq_exp_ℝ] at he
  rw [← (hs z).tsum_eq]
  refine (norm_tsum_le_tsum_norm (hsn z)).trans
    ((hasSum_le ?_ (hsn z).hasSum he).trans ?_)
  · intro m
    rw [norm_mul,norm_pow]
    exact majorant ha m (norm_nonneg _)
  linarith [Real.exp_le_exp.mpr h, Real.exp_one_lt_d9]

theorem entire {A : Set ℕ} (hA : ∀ N, ∃ j ≥ N, j ∈ A) (k : ℕ) :
    ∃ (a : ℕ → ℚ) (F : ℂ → ℂ), (∀ m, |a m| ≤ cap m) ∧
      (∀ m ≤ k, a m = 0) ∧ AnalyticOnNhd ℂ F Set.univ ∧
      (∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) ∧
      (∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z)) ∧
      ∀ j : ℕ, 0 < j →
        (laurent j (1/(1+j)) (fun m => (a m : ℂ)) ≠ 0 ↔ j ∈ A) ∧
        (jump j (1/(1+j)) F ≠ 0 ↔ j ∈ A) := by
  obtain ⟨a,ha,hk,he⟩ := interpolate hA k
  obtain ⟨F,hF,hb,hs,hn⟩ := realize ha
  refine ⟨a,F,ha,hk,hF,hb,hs,fun j hj => ⟨he j hj,?_⟩⟩
  exact (not_congr (jump_zero_iff hj hF.continuous (fun z hz => hb z hz.le)
    hn (fun z _ => hs z))).trans (he j hj)

end Stability.Slit.Interpolation

