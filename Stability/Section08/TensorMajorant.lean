import Stability.Section08.TensorDynamics

/-! # A common bound for the undamped cubic dynamics -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace Dynamics
variable (G : Dynamics n k)

structure Majorant (e : ℕ) (b : ℝ) : Prop where
  one : 1 ≤ b
  rate : Bound (G.P e) b
  lip : ∀ y p, sq y = 1 → sq p = 1 → ‖G.D e y - G.D e p‖ ≤ b * ‖y-p‖
  drift : ∀ y, sq y = 1 → penalty y ≤ 1/4 →
    fderiv ℝ penalty y (G.D e y) ≤ b * penalty y

theorem drift_bound {e : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ y p, ‖y‖ ≤ 1 → ‖p‖ ≤ 1 →
      ‖dr y (G.D e y) - dr p (G.D e p)‖ ≤ L * ‖y-p‖)
    {y : State n k} (hy : sq y = 1) (hw : penalty y ≤ 1/4) :
    fderiv ℝ penalty y (G.D e y) ≤
      (2 * Fintype.card (Constraint n k) * distanceConst n k * L) * penalty y := by
  obtain ⟨p,hp,hn⟩ := near hy hw
  have hh := h y p (unit_norm hy) (unit_norm (on_sheet hp).1)
  rw [G.invariant e p hp,sub_zero] at hh
  have hD := hh.trans (mul_le_mul_of_nonneg_left hn hl)
  have hc : |dot (rel y) (dr y (G.D e y))| ≤ Fintype.card (Constraint n k) *
      (√(penalty y) * (L * (distanceConst n k * √(penalty y)))) := by
    apply abs_sum_bound
    intro i
    rw [abs_mul]
    exact mul_le_mul (abs_le_root _ i) ((norm_le_pi_norm _ i).trans hD) (abs_nonneg _)
      (sqrt_nonneg _)
  rw [penalty_deriv]
  apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) (by norm_num : (0:ℝ) ≤ 2)).trans
  conv_rhs => rhs; rw [← sq_sqrt (penalty_nonneg y)]
  exact le_of_eq (by ring)

theorem majorize :
    ∃ b : ℕ → ℝ, RatForm (ι := Axis n k) (fun e _ => b e) ∧ ∀ e, G.Majorant e (b e) := by
  obtain ⟨a,ha,ha'⟩ := G.polyP.bound
  obtain ⟨l,hl,hl'⟩ := family_bound G.polyD
  obtain ⟨r,hr,hr'⟩ := family_bound (f := fun e y => dr y (G.D e y))
    (RatForm.linearized G.polyD)
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * (Fintype.card (Constraint n k) : ℝ) * distanceConst n k)
  let b (e : ℕ) := 1 + a e + l e + m * r e
  refine ⟨b,((RatForm.one.add ha).add hl).add ((RatForm.nat m).mul hr),fun e => ?_⟩
  have h₁ := (ha' e).1
  have h₂ := (hl' e).1
  have h₃ := (hr' e).1
  have h₄ : 0 ≤ (m:ℝ) * r e := by positivity
  refine ⟨by dsimp [b]; linarith,(ha' e).mono (by dsimp [b]; linarith),
    fun y p hy hp => ?_,fun y hy hw => ?_⟩
  · exact ((hl' e).2 y p (unit_norm hy) (unit_norm hp)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith) (norm_nonneg _))
  apply (G.drift_bound h₃ (hr' e).2 hy hw).trans
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hm.le h₃).trans
    (by dsimp [b]; linarith)) (penalty_nonneg _)

end Dynamics

end Stability.Uniform.Tensor

