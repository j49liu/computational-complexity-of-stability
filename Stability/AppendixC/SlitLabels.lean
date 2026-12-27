import Stability.AppendixC.SlitJump

/-! # Necessary labels for any failure of attraction -/
noncomputable section
namespace Stability.Slit.Orbit
open Real Set Filter Topology
open scoped ComplexConjugate

variable {X : Path} {C : ℝ} {F : ℂ → ℂ}
variable (h : Orbit C F X)
include h

theorem axis (hL : X.L 0 = 0) : Tendsto X.s atTop (𝓝 0) := by
  have hq : X.q 0 = 0 := by simp [Path.q,hL]
  have hd : ∀ t, 0 ≤ t → HasDerivAt (fun x => (X.s x ^ 2)⁻¹) 4 t := by
    intro t ht
    have hs := h.pos t ht
    have h₁ := ((h.s_deriv ht).pow 2).inv (pow_ne_zero _ hs.ne')
    convert h₁ using 1
    norm_num [Path.P,h.q_constant ht,hq]
    field_simp
    ring
  have he : ∀ᶠ t in atTop, 4*t ≤ (X.s t ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    obtain ⟨x,_,hx⟩ := exists_hasDerivAt_eq_slope _ _ ht
      (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) (fun y hy => hd y hy.1.le)
    rw [sub_zero,eq_div_iff ht.ne'] at hx
    linarith [inv_pos.mpr (pow_pos (h.pos _ le_rfl) 2)]
  have htop := tendsto_atTop_mono' atTop he (tendsto_id.const_mul_atTop (by norm_num))
  have ht : Tendsto (fun t => X.s t ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_inv] using tendsto_inv_atTop_zero.comp htop
  have ht' := ht.sqrt
  rw [Real.sqrt_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact Real.sqrt_sq (h.pos t ht).le

theorem necessary (hc : C ∈ Icc (0:ℝ) (2+1/1000))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z))
    (hne : ¬ Tendsto X.s atTop (𝓝 0)) :
    ∃ n : ℕ, 0 < n ∧ X.p 0 = n ∧ X.q 0 = 1/(1+n) ∧
      jump n (1/(1+n)) F = 0 ∧ (1/(1+(n:ℝ)))^4 / 3 < X.s 0 := by
  have hL : 0 < X.L 0 := (X.L_nonneg 0).lt_of_ne
    (fun he => hne (h.axis he.symm))
  obtain ⟨n,hn,hp,hj⟩ := h.zero_jump hc hf hF hr hL hne
  have hq := h.q_formula hL le_rfl
  rw [hp] at hq
  refine ⟨n,hn,hp,hq,?_⟩
  rw [← hq]
  exact ⟨hj,lt_of_not_ge (fun he => hne ((h.radial hc hL).small_entry le_rfl he))⟩

theorem finite_exception (hc : C ∈ Icc (0:ℝ) (2+1/1000))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z))
    {N : ℕ} (hj : ∀ n : ℕ, N < n → jump n (1/(1+n)) F ≠ 0)
    (hi : X.s 0 ≤ (1/(1+(N:ℝ)))^4 / 3) : Tendsto X.s atTop (𝓝 0) := by
  by_contra hne
  obtain ⟨n,_,_,_,hz,hs⟩ := h.necessary hc hf hF hr hne
  have hn : n ≤ N := le_of_not_gt (fun hn => hj n hn hz)
  have hl := one_div_le_one_div_of_le (show 0 < 1+(n:ℝ) by positivity)
    (add_le_add_right (Nat.cast_le.mpr hn) _)
  linarith [pow_le_pow_left₀ (by positivity) hl 4]

end Stability.Slit.Orbit
