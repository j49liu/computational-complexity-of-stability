import Stability.AppendixC.SlitQuotient

/-! # Lemma C.4 for the five-dimensional auxiliary field -/
noncomputable section
namespace Stability.Slit.Orbit
open Real Set Filter Topology Turns MeasureTheory
open Complex (I)
open scoped ComplexConjugate

variable {X : Path} {C t : ℝ} {F : ℂ → ℂ}
variable (h : Orbit C F X)
include h

theorem v_cont : ContinuousOn (X.v C) (Ici 0) := by
  intro t ht
  have hs := (h.s_deriv ht).continuousAt
  have hl := (h.L_deriv ht).continuousAt
  have hq := (h.q_deriv ht).continuousAt
  have hT := (h.T t ht).continuousAt
  have hd := (h.Dpos ht).ne'
  have hs' := (h.pos t ht).ne'
  have hu : ContinuousAt X.u t := (hT.pow 2).div
    ((h.A_deriv ht).continuousAt.add (hs.mul hl)) hd
  apply ContinuousAt.continuousWithinAt
  unfold Path.v Path.g Path.P Path.ω
  fun_prop (disch := assumption)

theorem μ_cont (hf : Differentiable ℂ F) : ContinuousOn (X.μ C F) (Ici 0) := by
  intro t ht
  have hs := (h.s_deriv ht).continuousAt
  have hl := (h.L_deriv ht).continuousAt
  have hq := (h.q_deriv ht).continuousAt
  have hz := (h.ζ_deriv ht).continuousAt
  have hT := (h.T t ht).continuousAt
  have hY := (h.Y t ht).continuousAt
  have hA := (h.A_deriv ht).continuousAt
  have hD : ContinuousAt X.D t := hA.add (hs.mul hl)
  have hd := (h.Dpos ht).ne'
  have hs' := (h.pos t ht).ne'
  have hu : ContinuousAt X.u t := (hT.pow 2).div hD hd
  have hp : ContinuousAt (X.P C) t := by unfold Path.P; fun_prop
  have hw : ContinuousAt X.ω t := hl.div hs hs'
  have hg : ContinuousAt (X.g C) t := by unfold Path.g; fun_prop
  have hv : ContinuousAt (X.v C) t := by unfold Path.v; fun_prop
  have hF := hf.continuous
  apply ContinuousAt.continuousWithinAt
  unfold Path.μ Path.M
  fun_prop (disch := simp [hd,hs'])

theorem T_zero (hf : Differentiable ℂ F) (ht : 0 ≤ t) : X.T t = 0 ↔ X.T 0 = 0 := by
  let f := fun x : ℝ => X.μ C F (max 0 x)
  have hc : Continuous f := (h.μ_cont hf).comp_continuous
    (by fun_prop) (fun x => mem_Ici.mpr (le_max_left _ _))
  let J := fun t : ℝ => ∫ x in (0:ℝ)..t, f x
  have hd : ∀ x, 0 ≤ x → HasDerivAt (fun y => exp (-J y) * X.T y) 0 x := by
    intro x hx
    have hi : HasDerivAt J (f x) x :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
        (hc.stronglyMeasurableAtFilter volume (𝓝 x)) (hc.continuousAt)
    convert hi.neg.exp.mul (h.T x hx) using 1
    simp only [f,max_eq_right hx]
    ring
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (C := 0) (f := fun y => exp (-J y) * X.T y) (f' := fun _ => 0)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) (fun x _ => by simp)
    t (right_mem_Icc.mpr ht)
  have he : exp (-J t)*X.T t = X.T 0 := by
    simpa [J,sub_eq_zero] using hm
  rw [← he,mul_eq_zero,or_iff_right (exp_pos _).ne']

/-- Lemma C.4. The squared distance from zero tends to zero for every
forward orbit of the auxiliary equation with L positive and p nonintegral. -/
theorem noninteger (hc : C ∈ Icc (0:ℝ) (2+1/1000))
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) (hL : 0 < X.L 0)
    (hn : ∀ n : ℤ, X.p 0 ≠ n) : Tendsto X.s atTop (𝓝 0) := by
  have hd := h.radial hc hL
  by_cases ht : X.T 0 = 0
  · refine hd.transverse_zero (a := 0) le_rfl (fun t ht' => ?_)
    simp [Path.u,(h.T_zero hf ht').mpr ht]
  have hT : ∀ t, 0 ≤ t → X.T t ≠ 0 := fun t ht' => mt (h.T_zero hf ht').mp ht
  have hp : 0 < X.p 0 := lt_of_le_of_ne
    (div_nonneg (X.A_nonneg _) (mul_nonneg (h.pos _ le_rfl).le hL.le))
    (Ne.symm (by simpa only [Int.cast_zero] using hn 0))
  exact hd.noninteger hp (h.q_formula hL le_rfl) hn hf hF hr
    (fun t ht' => h.u_formula ht' (hT t ht')) h.v_cont
    (fun t ht' => (X.v_im C t).trans (h.ω_formula hL ht'))
    (fun _ ht' => h.ζ_formula hL ht') (fun _ ht' => h.ζ_deriv ht')
    (fun t ht' => h.W_deriv hL ht' (hT t ht'))

end Stability.Slit.Orbit
