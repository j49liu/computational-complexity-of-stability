import Stability.Section08.ArcZero
import Stability.Section08.ArcStability
import Stability.Section08.Clock

/-! # Lyapunov stability under a positive time change off the origin

A nonzero finite arc stays away from zero. Its change of time can
therefore use a speed with no positive lower bound near the origin.
Bounded continuation in the arc test handles forward existence. -/

noncomputable section
namespace Stability.Uniform
open Plane Set Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f g : E → E}

private theorem ls_of_speed (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) (w : E → ℝ)
    (hw : ∀ z, z ≠ 0 → 0 < w z) (hc : ∀ z, z ≠ 0 → ContinuousAt w z)
    (he : ∀ z, z ≠ 0 → g z = w z • f z) (h : ODE.LS f) : ODE.LS g := by
  rw [arc_stability hf hf₀] at h
  rw [arc_stability hg hg₀]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  refine ⟨δ,hδ,fun v b hb hv hder => ?_⟩
  rcases arc_zero_or_nonzero hg hg₀ hb hder with h0 | hn
  · rw [h0 b (right_mem_Icc.mpr hb),norm_zero]
    exact hε
  let p (t : ℝ) := max 0 (min b t)
  have hm (t) : p t ∈ Icc 0 b := ⟨le_max_left _ _,max_le hb (min_le_left _ _)⟩
  let c (t : ℝ) := w (v (p t))
  have hce (t) (ht : t ∈ Icc 0 b) : c t = w (v t) := by
    simp only [c,p,min_eq_right ht.2,max_eq_right ht.1]
  have hp (t) : 0 < c t := hw _ (hn _ (hm t))
  have hcc : Continuous c := continuous_iff_continuousAt.mpr fun t =>
    (hc _ (hn _ (hm t))).comp (f := v ∘ p)
      ((hder _ (hm t)).continuousAt.comp (show Continuous p by unfold p; fun_prop).continuousAt)
  let τ := Function.invFun (clock c)
  have hτ : Function.LeftInverse τ (clock c) :=
    Function.leftInverse_invFun (clock_mono hcc hp).injective
  have hvτ (t) : (v ∘ τ) (clock c t) = v t := congrArg v (hτ t)
  have hcover (s) (hs : s ∈ Icc 0 (clock c b)) : ∃ t ∈ Icc 0 b, clock c t = s := by
    apply intermediate_value_Icc hb (fun t _ => (clock_deriv hcc t).continuousAt.continuousWithinAt)
    simpa using hs
  rw [← hvτ b]
  apply hd _ _ (clock_nonneg hcc hp hb)
  · rwa [show (v ∘ τ) 0 = v 0 by simpa using hvτ 0]
  intro s hs
  obtain ⟨t,ht,rfl⟩ := hcover s hs
  have hD : HasStrictDerivAt (clock c) (c t) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall (clock_deriv hcc)) hcc.continuousAt
  have hi := (hD.to_local_left_inverse (hp t).ne' (Eventually.of_forall hτ)).hasDerivAt
  have hdg := hder t ht
  rw [he _ (hn _ ht),← hce t ht] at hdg
  rw [hvτ]
  simpa only [inv_smul_smul₀ (hp t).ne'] using
    hdg.scomp_of_eq (clock c t) hi (hτ t).symm

theorem ls_speed_iff (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hf₀ : f 0 = 0) (w : E → ℝ) (hw : ∀ z, z ≠ 0 → 0 < w z) (hc : Continuous w)
    (he : ∀ z, g z = w z • f z) : ODE.LS g ↔ ODE.LS f := by
  have hg₀ : g 0 = 0 := by rw [he,hf₀,smul_zero]
  refine ⟨ls_of_speed hg hf hg₀ hf₀ (fun z => (w z)⁻¹)
    (fun z hz => inv_pos.mpr (hw z hz))
    (fun z hz => hc.continuousAt.inv₀ (hw z hz).ne') ?_,
    ls_of_speed hf hg hf₀ hg₀ w hw (fun _ _ => hc.continuousAt) (fun z _ => he z)⟩
  intro z hz
  rw [he,inv_smul_smul₀ (hw z hz).ne']

end Stability.Uniform
