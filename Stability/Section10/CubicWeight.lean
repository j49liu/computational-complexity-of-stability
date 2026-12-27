import Stability.Section10.CubicWeightBasic

/-! # Dissipation for the cubic under an additive perturbation

The derivative factors as an exponential times a linear combination
of the derivatives of two quadratic forms. Bounding these derivatives
gives an explicit bound in the maximum norm, valid also at zero. -/

noncomputable section
namespace Stability.Cubic
open Real Filter Topology

def dRadius (z w : Point) : ℝ := 2 * (z 0 * w 0 + z 1 * w 1)
def dNumerator (z w : Point) : ℝ := -10 * (z 0 * w 1 + z 1 * w 0)

private theorem radius_along {z w : Point} {v : ℝ → Point}
    (h : HasDerivAt v w 0) (hv : v 0 = z) :
    HasDerivAt (fun t => radiusSq (v t)) (dRadius z w) 0 := by
  have hd := ((hasDerivAt_pi.mp h 0).pow 2).add ((hasDerivAt_pi.mp h 1).pow 2)
  convert hd using 1
  · rfl
  simp only [hv, dRadius]
  norm_num
  ring

private theorem numerator_along {z w : Point} {v : ℝ → Point}
    (h : HasDerivAt v w 0) (hv : v 0 = z) :
    HasDerivAt (fun t => numerator (v t)) (dNumerator z w) 0 := by
  have hd := ((hasDerivAt_pi.mp h 0).const_mul (-10)).mul (hasDerivAt_pi.mp h 1)
  convert hd using 1
  · rfl
  simp only [hv, dNumerator]
  ring

theorem H_deriv (z w : Point) :
    fderiv ℝ H z w = exp (phase z) * ((1 - phase z) * dRadius z w + dNumerator z w) := by
  by_cases hz : z = 0
  · rw [hz, H_zero_deriv.fderiv]
    simp [dRadius, dNumerator]
  let v (t : ℝ) := z + t • w
  have hv : v 0 = z := by simp [v]
  have hd : HasDerivAt v w 0 := by
    simpa [v] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  have ha : HasFDerivAt H (fderiv ℝ H z) (v 0) := by
    rw [hv]
    exact (H_differentiable z).hasFDerivAt
  have hr := radius_along hd hv
  have hn := numerator_along hd hv
  have hr₀ := (radiusSq_pos hz).ne'
  have hh := hr.mul (hn.div hr (by simpa [hv] using hr₀)).exp
  have he := (ha.comp_hasDerivAt 0 hd).unique hh
  rw [he]
  simp only [Pi.div_apply, hv, phase]
  field_simp
  ring

private theorem polynomial_identity (z : Point) :
    (radiusSq z - numerator z) * dRadius z (G z) +
      radiusSq z * dNumerator z (G z) = -2 * radiusSq z ^ 3 := by
  simp [dRadius, dNumerator, G, radiusSq, numerator]
  ring

theorem H_deriv_G (z : Point) : fderiv ℝ H z (G z) = -2 * radiusSq z * H z := by
  by_cases hz : z = 0
  · simp [hz]
  have hr := (radiusSq_pos hz).ne'
  have he : (1 - phase z) * dRadius z (G z) + dNumerator z (G z) =
      -2 * radiusSq z ^ 2 := by
    apply mul_left_cancel₀ hr
    rw [mul_add, ← mul_assoc, phase, mul_sub, mul_one, mul_div_cancel₀ _ hr,
      polynomial_identity]
    ring
  rw [H_deriv, he, H]
  ring

private theorem pair_bound (z w : Point) (i j : Fin 2) :
    |z 0 * w i + z 1 * w j| ≤ 2 * (‖z‖ * ‖w‖) := by
  have hm (k l : Fin 2) : |z k * w l| ≤ ‖z‖ * ‖w‖ := by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm z k) (norm_le_pi_norm w l) (abs_nonneg _) (norm_nonneg _)
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add (hm 0 i) (hm 1 j))

theorem H_deriv_bound (z w : Point) :
    |fderiv ℝ H z w| ≤ 44 * exp 5 * ‖z‖ * ‖w‖ := by
  have hr : |dRadius z w| ≤ 4 * (‖z‖ * ‖w‖) := by
    rw [dRadius, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [pair_bound z w 0 1]
  have hn : |dNumerator z w| ≤ 20 * (‖z‖ * ‖w‖) := by
    rw [dNumerator, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 10)]
    linarith [pair_bound z w 1 0]
  have hp : |1 - phase z| ≤ 6 := by
    obtain ⟨ha, hb⟩ := abs_le.mp (phase_bound z)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [H_deriv, abs_mul, abs_of_pos (exp_pos _)]
  have hu := exp_le_exp.mpr (abs_le.mp (phase_bound z)).2
  have hh := mul_le_mul hp hr (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hh
  have hs := (abs_add_le ..).trans (add_le_add hh hn)
  refine (mul_le_mul hu hs (abs_nonneg _) (exp_pos _).le).trans_eq ?_
  ring

theorem H_deriv_norm (z : Point) : ‖fderiv ℝ H z‖ ≤ 44 * exp 5 * ‖z‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (H_deriv_bound z)

theorem H_smooth : ContDiff ℝ 1 H := by
  refine contDiff_one_iff_fderiv.mpr ⟨H_differentiable, continuous_iff_continuousAt.mpr ?_⟩
  intro z
  by_cases hz : z = 0
  · subst z
    rw [ContinuousAt, H_zero_deriv.fderiv]
    apply squeeze_zero_norm H_deriv_norm
    simpa using (continuousAt_id (x := (0 : Point))).norm.tendsto.const_mul (44 * exp 5)
  exact (H_regular hz).continuousAt_fderiv one_ne_zero

theorem H_perturbed (z w : Point) :
    fderiv ℝ H z (G z + w) ≤ -2 * ‖z‖^2 * H z + 44 * exp 5 * ‖z‖ * ‖w‖ := by
  rw [map_add, H_deriv_G]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left (norm_sq_le z) (by norm_num)) (H_nonneg z))
    ((le_abs_self _).trans (H_deriv_bound z w))

theorem dissipation : ∃ k > (0 : ℝ), ∀ z w : Point, z ≠ 0 →
    DifferentiableAt ℝ H z ∧
      fderiv ℝ H z (G z + w) ≤ -2 * ‖z‖^2 * H z + k * ‖z‖ * ‖w‖ :=
  ⟨44 * exp 5, by positivity, fun z w _ => ⟨H_differentiable z, H_perturbed z w⟩⟩

theorem H_pos {z : Point} (hz : z ≠ 0) : 0 < H z :=
  mul_pos (radiusSq_pos hz) (exp_pos _)

theorem H_strict {z : Point} (hz : z ≠ 0) : fderiv ℝ H z (G z) < 0 := by
  rw [H_deriv_G]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (radiusSq_pos hz)) (H_pos hz)

/-- A single threshold works for all perturbations with this growth bound. -/
theorem H_negative (M : ℝ) (hM : 0 ≤ M) :
    ∃ R > (0 : ℝ), ∀ z w : Point, ‖w‖ ≤ M * (1 + ‖z‖) → R ≤ H z →
      fderiv ℝ H z (G z + w) < 0 := by
  obtain ⟨_, b, _, hb, h⟩ := compare
  let k := 44 * exp 5
  have hk : 0 < k := by unfold k; positivity
  refine ⟨b + k * M + 1, by positivity, fun z w hw hz => ?_⟩
  have h₁ : 1 < ‖z‖ := by
    by_contra! hn
    have h₂ := mul_le_mul_of_nonneg_left
      (show ‖z‖^2 ≤ 1 from pow_le_one₀ (norm_nonneg _) hn) hb.le
    linarith [(h z).2, mul_nonneg hk.le hM]
  have hp : 0 < ‖z‖ := zero_lt_one.trans h₁
  have hu : k * M < H z := by linarith
  have hw' : ‖w‖ ≤ M * (2 * ‖z‖) :=
    hw.trans (mul_le_mul_of_nonneg_left (by linarith) hM)
  refine (H_perturbed z w).trans_lt ?_
  have he : k * ‖z‖ * ‖w‖ < 2 * ‖z‖^2 * H z := by
    calc
      _ ≤ k * ‖z‖ * (M * (2 * ‖z‖)) := mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = 2 * ‖z‖^2 * (k * M) := by ring
      _ < _ := mul_lt_mul_of_pos_left hu (by positivity)
  change -2 * ‖z‖^2 * H z + k * ‖z‖ * ‖w‖ < 0
  linarith

end Stability.Cubic
