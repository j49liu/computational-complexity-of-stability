import Stability.Section08.Frame

/-! # Normalization and parity of the angular field

The Euclidean norm of the real coordinate vector gives the radial
scale. The norm used on the product space is uniformly comparable
to it. Negating all coordinates preserves the scalar forcing terms
and reverses every velocity. -/
noncomputable section
namespace Stability.Uniform.Direction
open Base

variable {k : ℕ}

private def euclidean (k : ℕ) : Direction k ≃L[ℝ] EuclideanSpace ℝ (Fin (3*k+3+2)) :=
  (frame k).trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm

private theorem norm_sq (x : Direction k) : ‖euclidean k x‖^2 = mass x := by
  rw [EuclideanSpace.norm_sq_eq,← frame_mass]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.norm_eq_abs,sq_abs]
    rfl

theorem unit_bounds (k : ℕ) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x : Direction k, mass x = 1 → 1/b ≤ ‖x‖ ∧ ‖x‖ ≤ b := by
  let L := euclidean k
  let b := max 1 (max ‖L.toContinuousLinearMap‖ ‖L.symm.toContinuousLinearMap‖)
  have hb : 1 ≤ b := le_max_left _ _
  have hl : ‖L.toContinuousLinearMap‖ ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hr : ‖L.symm.toContinuousLinearMap‖ ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨b,hb,fun x hx => ?_⟩
  have he : ‖L x‖ = 1 := by
    have hu : ‖L x‖^2 = 1 := (norm_sq x).trans hx
    exact (sq_eq_one_iff.mp hu).resolve_right (by linarith [norm_nonneg (L x)])
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < b),mul_comm]
    exact he.ge.trans ((L.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg _)))
  · have hu : ‖L.symm (L x)‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖L x‖ :=
      L.symm.toContinuousLinearMap.le_opNorm (L x)
    rw [L.symm_apply_apply,he,mul_one] at hu
    exact hu.trans hr

theorem scale (x : Direction k) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ y, mass y = 1 ∧ x = r • y := by
  have hr : 0 < ‖euclidean k x‖ := norm_pos_iff.mpr fun h =>
    hx ((euclidean k).injective (h.trans (map_zero _).symm))
  refine ⟨_,hr,‖euclidean k x‖⁻¹ • x,?_,(smul_inv_smul₀ hr.ne' x).symm⟩
  rw [← norm_sq,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_cancel₀ hr.ne',one_pow]

private theorem field_neg (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Base k) :
    field D P (-x) = -field D P x := by
  have ha : alpha (-x) = alpha x := by simp [alpha]
  have hx : X (-x) = X x := by funext i; simp [X]
  have hb : B (-x) = B x := by simp [B]
  have hf (i) : force D P (-x) i = force D P x i := by
    simp [force,ha,hx,hb,input]
  have hd : dot D P (-x) = -dot D P x := by
    simp [dot,hf,Finset.sum_neg_distrib]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
  · simp [field,spin]
  · simp [field,spin]
  · simp [field,hf,hb,hd]
    ring
  · simp [field,hd]

theorem odd (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k) (x : Direction k) :
    cleared D P j (-x) = -cleared D P j x := by
  have hs : speed (-x) = speed x := by simp [speed]
  have hr : rate D j (-x) = rate D j x := by simp [rate,X,output,alpha,B]
  have ht : tangent D P (-x) = -tangent D P x := by
    refine Prod.ext (field_neg D P x.1) (Prod.ext ?_ ?_) <;> simp [tangent,output,alpha,B]
  rw [cleared,hs,ht,hr,smul_neg,← neg_add,smul_neg,cleared]

theorem sample (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k) :
    ∃ x : Direction k, mass x = 1 ∧ cleared D P j x ≠ 0 := by
  let x : Direction k := ((1,0,0,0),0,0)
  have hx : mass x = 1 := by simp [x,mass,energy,alpha,X,B]
  have hs : 0 < speed x := lt_of_lt_of_le (by norm_num) (speed_bounds hx).1
  have hr : rate D j x = 0 := by simp [rate,x]
  refine ⟨x,hx,fun h => ?_⟩
  rw [cleared,hr,zero_smul,add_zero] at h
  have ht := (smul_eq_zero.mp h).resolve_left hs.ne'
  have he := congrArg (fun z : Direction k => z.1.1) ht
  simp [tangent,field,spin,x] at he

end Stability.Uniform.Direction

