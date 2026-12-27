import Stability.AppendixC.SlitJump

/-! # The invariant graph for a zero of the contour integral -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)

variable {X : Path} {p q C : ℝ} {F J : ℂ → ℂ}

/-- A vanishing contour integral makes the small particular solution
single-valued on the punctured plane. -/
theorem graph (h : Small p q) (hp : rotation p = 1) (hf : Differentiable ℂ F)
    (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) (hj : jump p q F = 0) :
    ∃ J U : ℂ → ℂ, (∀ w, HasDerivAt J (kernel p q F w) w) ∧
      (∀ w, U (Complex.exp w) = H p q w * J w) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ 4*q^4 → ‖U z‖ ≤ 10*q) := by
  obtain ⟨J,hJ,hb⟩ := small_primitive h hF hf
  have hc : Cover p q F (fun w => H p q w * J w) :=
    ⟨solution hJ,onStrip h hF hf hJ hb⟩
  have ht : Function.Periodic (fun w => H p q w * J w) period := by
    intro w
    dsimp only
    rw [H_period,hp,one_mul,J_period hp hf hJ,hj,add_zero]
  refine ⟨J,fun z => H p q (branch z) * J (branch z),hJ,fun w => ?_,
    fun z hz hr => hc.bound_branch hz hr⟩
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (exp_branch (Complex.exp_ne_zero w))
  dsimp only
  rw [hn]
  exact ht.int_mul n w

theorem Orbit.graph_invariant (h : Orbit C F X)
    (hf : Differentiable ℂ F) (hL : 0 < X.L 0) (hT : X.T 0 ≠ 0)
    {U : ℂ → ℂ} (hJ : ∀ w, HasDerivAt J (kernel (X.p 0) (X.q 0) F w) w)
    (hU : ∀ w, U (Complex.exp w) = H (X.p 0) (X.q 0) w * J w)
    (hi : X.W 0 = U (X.ζ 0)) (t : ℝ) (ht : 0 ≤ t) :
    X.W t = U (X.ζ t) := by
  have hz₀ : X.ζ 0 ≠ 0 := norm_pos_iff.mp (by rwa [Path.norm_ζ])
  have ht' : ∀ t, 0 ≤ t → X.T t ≠ 0 := fun t hy => mt (h.T_zero hf hy).mp hT
  obtain ⟨w,_,hw,he⟩ := lift h.v_cont hz₀ (fun _ hy => h.ζ_deriv hy)
  obtain ⟨κ,hκ⟩ := variation (W := X.W) hJ hw (by
    intro y hy
    rw [forcing,Complex.exp_neg,he y hy,← div_eq_mul_inv]
    exact h.W_deriv hL hy (ht' y hy))
  rw [hκ 0 le_rfl,← he 0 le_rfl,hU] at hi
  have hzero : κ = 0 := by linear_combination (mul_left_cancel₀ (H_ne _ _ _) hi)
  rw [hκ t ht,hzero,add_zero,← he t ht,hU]

theorem Orbit.lower (h : Orbit C F X) (hf : Differentiable ℂ F)
    (hL : 0 < X.L 0) (hT : X.T 0 ≠ 0)
    (hC : 2*(1+(10*X.q 0)^2) < C*(1-X.q 0))
    (hs : X.q 0 ^ 4 ≤ X.s 0)
    (hb : ∀ t, 0 ≤ t → X.s t = X.q 0 ^ 4 → ‖X.W t‖ ≤ 10*X.q 0)
    (t : ℝ) (ht : 0 ≤ t) : X.q 0 ^ 4 ≤ X.s t := by
  apply le_of_neg_le_neg
  refine image_le_of_deriv_right_lt_deriv_boundary
    (f := fun x => -X.s x) (B := fun _ => -(X.q 0 ^ 4)) (B' := fun _ => 0)
    (a := 0) (b := t)
    (fun x hx => (h.s_deriv hx.1).neg.continuousAt.continuousWithinAt)
    (fun x hx => (h.s_deriv hx.1).neg.hasDerivWithinAt) (neg_le_neg hs)
    (fun _ => hasDerivAt_const _ _) (fun x hx he => ?_) (right_mem_Icc.mpr ht)
  have he' : X.s x = X.q 0 ^ 4 := neg_injective he
  have hT' := mt (h.T_zero hf hx.1).mp hT
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hb x hx.1 he') 2
  have h₂ : 2 < C*X.u x := by
    rw [h.u_formula hx.1 hT',← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith
  have h₃ : 0 < X.P C x := by
    rw [Path.P,h.q_constant hx.1,he']
    linarith [mul_lt_mul_of_pos_right h₂ (pow_pos (h.q_pos hL le_rfl) 8)]
  exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) h₃) (h.pos _ hx.1))

theorem Orbit.graph_trap (h : Orbit C F X)
    (hc : C ∈ Icc (0:ℝ) (2+1/1000)) (hf : Differentiable ℂ F)
    (hL : 0 < X.L 0) (hT : X.T 0 ≠ 0)
    (hC : 2*(1+(10*X.q 0)^2) < C*(1-X.q 0))
    (hs : X.s 0 ∈ Icc (X.q 0 ^ 4) (4*X.q 0 ^ 4))
    {U : ℂ → ℂ} (hJ : ∀ w, HasDerivAt J (kernel (X.p 0) (X.q 0) F w) w)
    (hU : ∀ w, U (Complex.exp w) = H (X.p 0) (X.q 0) w * J w)
    (hb : ∀ z, z ≠ 0 → ‖z‖ ≤ 4*(X.q 0)^4 → ‖U z‖ ≤ 10*(X.q 0))
    (hi : X.W 0 = U (X.ζ 0)) (t : ℝ) (ht : 0 ≤ t) :
    X.s t ∈ Icc (X.q 0 ^ 4) (4*X.q 0 ^ 4) := by
  refine ⟨h.lower hf hL hT hC hs.1 ?_ t ht,
    (h.radial hc hL).trap le_rfl hs.2 (Or.inr le_rfl) ht⟩
  intro x hx he
  rw [h.graph_invariant hf hL hT hJ hU hi x hx]
  apply hb
  · exact norm_pos_iff.mp (by rw [Path.norm_ζ]; exact h.L_pos hL hx)
  rw [Path.norm_ζ]
  unfold Path.s at he
  linarith [X.A_nonneg x,h.L_pos hL hx]

end Stability.Slit
