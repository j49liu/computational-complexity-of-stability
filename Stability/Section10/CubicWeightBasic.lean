import Stability.Section10.EuclideanGrowth

/-! # The Liu–Fitzsimmons cubic and its scalar weight

The ambient norm on the plane is the maximum norm. The weight uses
the square of the Euclidean radius. Division by zero in Lean returns
zero, so the formula also gives the required value at the origin. -/

noncomputable section
namespace Stability.Cubic
open Real Filter Topology

abbrev Point := Fin 2 → ℝ

def G (z : Point) : Point :=
  ![4*z 0^3 - z 0^2*z 1 - 6*z 0*z 1^2 - z 1^3,
    z 0^3 + 4*z 0^2*z 1 + z 0*z 1^2 - 6*z 1^3]

def radiusSq (z : Point) : ℝ := z 0^2 + z 1^2
def numerator (z : Point) : ℝ := -10 * z 0 * z 1
def phase (z : Point) : ℝ := numerator z / radiusSq z
def H (z : Point) : ℝ := radiusSq z * exp (phase z)

@[simp] theorem G_zero : G 0 = 0 := by
  ext i
  fin_cases i <;> simp [G]

@[simp] theorem H_zero : H 0 = 0 := by simp [H, radiusSq]

theorem radiusSq_nonneg (z : Point) : 0 ≤ radiusSq z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem H_nonneg (z : Point) : 0 ≤ H z := mul_nonneg (radiusSq_nonneg z) (exp_pos _).le

theorem norm_sq_le (z : Point) : ‖z‖^2 ≤ radiusSq z := by
  rw [← le_sqrt (norm_nonneg _) (radiusSq_nonneg _)]
  apply (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr
  intro i
  rw [le_sqrt (norm_nonneg _) (radiusSq_nonneg _), Real.norm_eq_abs, sq_abs]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem radiusSq_pos {z : Point} (hz : z ≠ 0) : 0 < radiusSq z :=
  (pow_pos (norm_pos_iff.mpr hz) _).trans_le (norm_sq_le z)

theorem radiusSq_le (z : Point) : radiusSq z ≤ 2 * ‖z‖^2 := by
  have h (i : Fin 2) : z i ^ 2 ≤ ‖z‖^2 :=
    sq_le_sq' (abs_le.mp (norm_le_pi_norm z i)).1 (abs_le.mp (norm_le_pi_norm z i)).2
  rw [radiusSq, two_mul]
  exact add_le_add (h 0) (h 1)

theorem phase_bound (z : Point) : |phase z| ≤ 5 := by
  by_cases hz : z = 0
  · simp [hz, phase, numerator]
  rw [phase, abs_div, abs_of_pos (radiusSq_pos hz), div_le_iff₀ (radiusSq_pos hz)]
  unfold numerator radiusSq
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z 0 - z 1)],
    by nlinarith [sq_nonneg (z 0 + z 1)]⟩

theorem compare : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ z, a * ‖z‖^2 ≤ H z ∧ H z ≤ b * ‖z‖^2 := by
  refine ⟨exp (-5), 2 * exp 5, exp_pos _, by positivity, fun z => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp (phase_bound z)
  rw [H, mul_comm (radiusSq z), mul_right_comm 2, mul_comm (2 * ‖z‖^2)]
  exact ⟨mul_le_mul (exp_le_exp.mpr hl) (norm_sq_le z) (sq_nonneg _) (exp_pos _).le,
    mul_le_mul (exp_le_exp.mpr hu) (radiusSq_le z) (radiusSq_nonneg z) (exp_pos _).le⟩

theorem H_zero_deriv : HasFDerivAt (𝕜 := ℝ) H 0 0 := by
  obtain ⟨_, b, _, _, hu⟩ := compare
  apply hasFDerivAt_iff_tendsto.mpr
  simp only [H_zero, sub_zero, zero_apply]
  refine squeeze_zero (fun z => by positivity) (g := fun z => b * ‖z‖) (fun z => ?_) ?_
  · rw [Real.norm_of_nonneg (H_nonneg _)]
    by_cases hz : z = 0
    · simp [hz]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz)]
    exact (hu z).2.trans_eq (by ring)
  simpa using (continuousAt_id (x := (0 : Point))).norm.tendsto.const_mul b

theorem H_regular {z : Point} (hz : z ≠ 0) : ContDiffAt ℝ 1 H z := by
  have h₀ : ContDiffAt ℝ 1 (fun z : Point => z 0) z := (contDiff_apply ℝ ℝ 0).contDiffAt
  have h₁ : ContDiffAt ℝ 1 (fun z : Point => z 1) z := (contDiff_apply ℝ ℝ 1).contDiffAt
  have hr : ContDiffAt ℝ 1 radiusSq z := (h₀.pow 2).add (h₁.pow 2)
  have hn : ContDiffAt ℝ 1 numerator z := (contDiffAt_const.mul h₀).mul h₁
  exact hr.mul (hn.div hr (radiusSq_pos hz).ne').exp

theorem H_differentiable : Differentiable ℝ H := by
  intro z
  by_cases hz : z = 0
  · exact hz ▸ H_zero_deriv.differentiableAt
  exact (H_regular hz).differentiableAt one_ne_zero

theorem H_continuous : Continuous H := H_differentiable.continuous

end Stability.Cubic
