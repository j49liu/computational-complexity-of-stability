import Stability.AppendixC.SlitInteger
import Stability.AppendixC.SlitConvergence

/-! # Nonconvergence forces an integral label and a zero period -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns
open Complex (I)
open scoped ComplexConjugate

theorem angle_large {θ ω : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt θ (ω x) x)
    (hω : ∀ x, a ≤ x → 1/2 ≤ ω x) (N : ℕ) :
    ∃ b, a ≤ b ∧ ∀ t, b ≤ t → 0 ≤ θ t ∧ N ≤ ⌊θ t/(2*π)⌋₊ := by
  let b := max (a+1) (a + 2*(N*(2*π)-θ a))
  have hb := le_max_left (a+1) (a + 2*(N*(2*π)-θ a))
  refine ⟨b,(show a ≤ a+1 by linarith).trans hb,fun t ht => ?_⟩
  have hat : a < t := (show a < a+1 by linarith).trans_le (hb.trans ht)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hat
    (fun y hy => (hd y hy.1).continuousAt.continuousWithinAt) (fun y hy => hd y hy.1.le)
  have h₁ := hω x hx.1.le
  rw [he,le_div_iff₀ (sub_pos.mpr hat)] at h₁
  have h₂ : (N:ℝ) * (2*π) ≤ θ t := by
    linarith [(le_max_right (a+1) (a + 2*(N*(2*π)-θ a))).trans ht]
  exact ⟨le_trans (by positivity) h₂,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr h₂)⟩

theorem jump_growth {p q a : ℝ} {F J : ℂ → ℂ} {w W : ℝ → ℂ} {ω : ℝ → ℝ} {κ : ℂ}
    (h : Small p q) (hp : rotation p = 1) (hf : Differentiable ℂ F)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hb : OnStrip q (fun z => H p q z * J z)) (hj : jump p q F ≠ 0)
    (hw : ∀ t, a ≤ t → HasDerivAt (fun y => (w y).im) (ω t) t)
    (hω : ∀ t, a ≤ t → 1/2 ≤ ω t)
    (he : ∀ t, a ≤ t → exp (w t).re ∈ Icc (q^4/5) (4*q^4))
    (hκ : ∀ t, a ≤ t → W t = H p q (w t) * (J (w t) + κ)) :
    ∃ b, a ≤ b ∧ ∀ t, b ≤ t → 2 ≤ ‖W t‖ := by
  have hq := h.qpos
  obtain ⟨N,hN⟩ := grows (κ := κ) (b := 10*q)
    (a := (q^4/5)^p * exp (-(strength q / (q^4/5)))) (by positivity) hj
  obtain ⟨b,hab,hb'⟩ := angle_large hw hω N
  refine ⟨b,hab,fun t ht => ?_⟩
  have hat := hab.trans ht
  let j := ⌊(w t).im/(2*π)⌋₊
  let z := logPoint (w t).re ((w t).im - 2*π*j)
  have hh := integer_turn hp hf hJ z κ j
  rw [show z+j*period=w t from split_turn _ _] at hh
  rw [hκ t hat,hh]
  exact hN j (hb' t ht).2 _ _ (hb _ (he t hat).2 _ (floor_turn (hb' t ht).1))
    (H_annulus h (he t hat).1 _)

theorem Radial.eventually_small {s u : ℝ → ℝ} {C q a : ℝ} (h : Radial C q s u)
    (ha : 0 ≤ a) (hu : ∀ t, a ≤ t → u t ≤ 1/4) : Tendsto s atTop (𝓝 0) := by
  have hq := h.label
  refine h.tends ha (d := q^4) (by positivity) (fun t ht => ?_)
  refine le_trans ?_ (rate_bound (h.pos t (ha.trans ht)))
  have hm := (mul_le_mul_of_nonneg_left (hu t ht) h.cost.1).trans
    (mul_le_mul_of_nonneg_right h.cost.2 (show (0:ℝ) ≤ 1/4 by norm_num))
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ q^4 by positivity),
    show 0 ≤ q^4 by positivity]

namespace Orbit

variable {X : Path} {C : ℝ} {F : ℂ → ℂ}
variable (h : Orbit C F X)
include h

theorem zero_jump (hc : C ∈ Icc (0:ℝ) (2+1/1000))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) (hL : 0 < X.L 0)
    (hne : ¬ Tendsto X.s atTop (𝓝 0)) :
    ∃ n : ℕ, 0 < n ∧ X.p 0 = n ∧ jump n (X.q 0) F = 0 := by
  have hd := h.radial hc hL
  obtain ⟨hq,a,ha,hs⟩ := hd.annulus hne
  have hlabel := h.q_formula hL le_rfl
  have hp₀ : 0 ≤ X.p 0 :=
    div_nonneg (X.A_nonneg _) (mul_nonneg (h.pos _ le_rfl).le hL.le)
  have hp : 0 < X.p 0 := by
    rcases hp₀.eq_or_lt with he|hl
    · rw [hlabel,← he] at hq
      norm_num at hq
    exact hl
  have hsmall : Small (X.p 0) (X.q 0) := ⟨hp,hlabel,hq⟩
  have hn : ∃ n : ℤ, X.p 0 = n := by
    by_contra! hn
    exact hne (h.noninteger hc hf hF hr hL hn)
  obtain ⟨n,hn⟩ := hn
  have hn' : 0 < n := by exact_mod_cast (hn ▸ hp : (0:ℝ) < n)
  have hN : X.p 0 = (n.toNat:ℝ) := by
    rw [hn,← Int.cast_natCast,Int.toNat_of_nonneg hn'.le]
  refine ⟨n.toNat,by omega,hN,?_⟩
  rw [← hN]
  by_contra hj
  have ht₀ : X.T 0 ≠ 0 := by
    intro ht
    refine hne (hd.transverse_zero (a := 0) le_rfl (fun t ht' => ?_))
    simp [Path.u,(h.T_zero hf ht').mpr ht]
  have hT : ∀ t, 0 ≤ t → X.T t ≠ 0 := fun t ht' => mt (h.T_zero hf ht').mp ht₀
  obtain ⟨J,hJ,hb⟩ := small_primitive hsmall hF hf
  have hz₀ : X.ζ 0 ≠ 0 := norm_pos_iff.mp (by rwa [Path.norm_ζ])
  obtain ⟨w,κ,_,hw,he,hκ⟩ := trajectory h.v_cont hz₀ (fun _ ht => h.ζ_deriv ht)
    hJ (W := X.W) (fun t ht => h.W_deriv hL ht (hT t ht))
  obtain ⟨b,hab,hb'⟩ := jump_growth (a := a) hsmall (by rw [hn,rotation_int]) hf hJ
    (onStrip hsmall hF hf hJ hb) hj (fun t ht => hw t (ha.trans ht))
    (fun t ht => by
      rw [Path.v_im,h.ω_formula hL (ha.trans ht)]
      exact (hsmall.annulus (hs t ht)).1.1)
    (fun t ht => by
      rw [he t (ha.trans ht),h.ζ_formula hL (ha.trans ht)]
      exact (hsmall.annulus (hs t ht)).2)
    (fun t ht => hκ t (ha.trans ht))
  refine hne (hd.eventually_small (ha.trans hab) (fun t ht => ?_))
  have ht' := (ha.trans hab).trans ht
  rw [h.u_formula ht' (hT t ht'),div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [hb' t ht,hd.label]

end Orbit
end Stability.Slit
