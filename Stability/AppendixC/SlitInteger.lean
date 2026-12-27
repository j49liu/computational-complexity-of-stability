import Stability.AppendixC.SlitTrajectory

/-! # The integer monodromy criterion

The contour integral on the unit circle gives the change of a primitive
in one turn. At an integer label this change adds on successive turns. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns MeasureTheory
open Complex (I)

variable {p q : ℝ} {F J : ℂ → ℂ}

def jump (p q : ℝ) (F : ℂ → ℂ) :=
  ∫ x in (0:ℝ)..(2*π), kernel p q F (logPoint 0 x) * I

theorem integral_jump (hf : Differentiable ℂ F)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) :
    jump p q F = J period - J 0 := by
  have hc : Continuous (fun x => kernel p q F (logPoint 0 x) * I) :=
    ((kernel_cont p q hf).comp (by unfold logPoint; fun_prop)).mul continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 2*π) (f := J ∘ logPoint 0)
    (fun x _ => (hJ _).comp x (logPoint_deriv 0 x)) (hc.intervalIntegrable _ _)
  simpa [jump,period,logPoint] using he

theorem rotation_int (n : ℤ) : rotation n = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨n,?_⟩
  push_cast
  ring

theorem J_period (hp : rotation p = 1) (hf : Differentiable ℂ F)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) (w : ℂ) :
    J (w+period) = J w + jump p q F := by
  let A := fun w => J (w+period)-J w
  have hd : ∀ z, HasDerivAt A 0 z := by
    intro z
    have he := kernel_period p q F z
    rw [hp,one_mul] at he
    have h := ((hJ _).comp z ((hasDerivAt_id' z).add_const period)).sub (hJ z)
    simpa only [A,Function.comp_def,mul_one,he,sub_self] using! h
  have ha := is_const_of_deriv_eq_zero (f := A) (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) w 0
  simp only [A,zero_add] at ha
  rw [integral_jump hf hJ]
  linear_combination ha

theorem integer_turn (hp : rotation p = 1) (hf : Differentiable ℂ F)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w) (w κ : ℂ) (j : ℕ) :
    H p q (w+j*period) * (J (w+j*period)+κ) =
      H p q w * J w + H p q w * (κ + j * jump p q F) := by
  have he : H p q (w+j*period) = H p q w ∧
      J (w+j*period) = J w + j * jump p q F := by
    induction j with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,H_period,hp,one_mul,ih.1,
        J_period hp hf hJ,ih.2]
      exact ⟨rfl,by ring⟩
  rw [he.1,he.2]
  ring

theorem floor_turn {θ : ℝ} (hθ : 0 ≤ θ) :
    θ - 2*π*⌊θ/(2*π)⌋₊ ∈ Icc (0:ℝ) (2*π) := by
  have hπ : 0 < 2*π := by positivity
  have hl := (le_div_iff₀ hπ).mp (Nat.floor_le (div_nonneg hθ hπ.le))
  have hh := (div_lt_iff₀ hπ).mp (Nat.lt_floor_add_one (θ/(2*π)))
  constructor <;> linarith

theorem H_annulus (h : Small p q) {x : ℝ} (hx : q^4/5 ≤ exp x) (θ : ℝ) :
    (q^4/5)^p * exp (-(strength q / (q^4/5))) ≤ ‖H p q (logPoint x θ)‖ := by
  have hq := h.qpos
  rw [H_logPoint]
  refine mul_le_mul (Real.rpow_le_rpow (by positivity) hx h.pos.le)
    (Real.exp_le_exp.mpr ?_) (exp_pos _).le (Real.rpow_pos_of_pos (exp_pos _) _).le
  have hs : 0 ≤ strength q := sq_nonneg _
  refine (neg_le_neg (div_le_div_of_nonneg_left hs (by positivity) hx)).trans ?_
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one θ) hs]

theorem grows {a b : ℝ} {d κ : ℂ} (ha : 0 < a) (hd : d ≠ 0) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ U B : ℂ, ‖U‖ ≤ b → a ≤ ‖B‖ →
      2 ≤ ‖U + B * (κ+j*d)‖ := by
  have hd' := norm_pos_iff.mpr hd
  obtain ⟨N,hN⟩ := exists_nat_gt (((2+b)/a + ‖κ‖) / ‖d‖)
  refine ⟨N,fun j hj U B hU hB => ?_⟩
  have hl := (div_lt_iff₀ hd').mp (hN.trans_le (Nat.cast_le.mpr hj))
  have h₁ := norm_sub_le (κ+j*d) κ
  rw [add_sub_cancel_left,norm_mul,Complex.norm_natCast] at h₁
  have h₂ := (div_le_iff₀ ha).mp (show (2+b)/a ≤ ‖κ+j*d‖ by linarith)
  have h₃ := norm_sub_le (U+B*(κ+j*d)) U
  rw [add_sub_cancel_left,norm_mul] at h₃
  linarith [mul_le_mul_of_nonneg_right hB (norm_nonneg (κ+j*d))]

end Stability.Slit
