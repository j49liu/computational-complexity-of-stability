import Stability.Section07.Physical

/-! The physical field has zero derivative at the origin for time
exponents d ≥ 2. This estimate uses only a local bound on the tangent
part. No differentiation of polar coordinates at zero is involved. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Real

variable {n : ℕ} {F : Space n → Space n}

theorem radius_sq_le (x : Space n) : radius x ^ 2 ≤ ((n:ℝ)+2)*‖x‖^2 := by
  rw [radius_sq]
  calc
    _ ≤ ∑ _ : Fin (n+2), ‖x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (coord x) i) 2
      simpa [coord,Real.norm_eq_abs] using hh
    _ = _ := by simp

namespace Law
variable (A : Law F)

theorem norm_bound {x : Space n} (hx : x ≠ 0) (hm : radius x ≤ 1) :
    ‖F x‖ ≤ radius x ^ A.d * (2 * ‖A.T x‖ + 3 * A.γ) := by
  have hp := radius_pos hx
  have hg := A.damping
  have hs (m : ℕ) : (radius x ^ 2)^m ≤ 1 := pow_le_one₀ (sq_nonneg _) (pow_le_one₀ hp.le hm)
  have hχ : |A.χ x| ≤ 2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (A.parity x hm)
    rw [abs_le]
    constructor <;> linarith [hs (A.k-4*A.J)]
  have hd : |A.β x - A.damp x| ≤ 3*A.γ := by
    have hb := A.bounded x
    rw [max_eq_left (hs _),mul_one] at hb
    have h₁ : A.damp x ≤ A.γ * 2 := mul_le_mul_of_nonneg_left
      (by linarith [hs (A.k-4*A.J),hs A.k]) hg.le
    have h₂ : 0 ≤ A.damp x := by unfold damp; positivity
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]
  rw [A.equation x hx,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos hp A.d)]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine add_le_add (mul_le_mul_of_nonneg_right hχ (norm_nonneg _)) ?_
  exact (mul_le_of_le_one_right (abs_nonneg _) ((norm_le_radius _).trans hm)).trans hd

theorem linearization (hd : 2 ≤ A.d) (hc : ContinuousAt A.T 0) :
    HasFDerivAt (𝕜 := ℝ) F 0 0 := by
  have hg := A.damping
  let L := 2*(‖A.T 0‖+1)+3*A.γ
  have hp : 0 < L := by unfold L; positivity
  have hl : Tendsto (fun x : Space n => ((n:ℝ)+2)*‖x‖*L) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.continuousAt (x := (0 : Space n))).tendsto.const_mul
      ((n:ℝ)+2)).mul_const L
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hpos
  filter_upwards [hl.eventually (gt_mem_nhds hpos),
    hc.norm.eventually (gt_mem_nhds (by linarith : ‖A.T 0‖ < ‖A.T 0‖+1)),
    (radius_cont.continuousAt (x := (0:Space n))).eventually
      (gt_mem_nhds (by rw [radius_zero]; norm_num : radius (0:Space n) < 1))]
      with x hx hT hr
  simp only [zero_add,A.zero,zero_apply,sub_zero]
  by_cases he : x = 0
  · simp [he,A.zero]
  have h₁ := (pow_le_pow_of_le_one (radius_pos he).le hr.le hd).trans (radius_sq_le x)
  have h₂ : 2*‖A.T x‖+3*A.γ ≤ L := by unfold L; linarith
  refine (A.norm_bound he hr.le).trans ((mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (show ((n:ℝ)+2)*‖x‖^2*L = ((n:ℝ)+2)*‖x‖*L*‖x‖ by ring))
    (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))

end Law
end Stability.Radial
