import Stability.Section06.PeriodTubePull

/-! A short ambient trajectory through a point of a tube lifts by the
local inverse. If all sufficiently short arcs preserve the code, its
derivative annihilates the pulled back field at that point. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube
open Filter Set Topology Stability.Period.Routing.Cross
open Stability.Period.Section (E code Control)
open scoped ContDiff

variable {ι : Box → U} {G : U → U} {z : Box} {W : Set Box}
    {T : Set ℝ} {R : Set E} {e : Box → E} {r : ℝ}

theorem local_path (hi : ContDiffAt ℝ 1 ι z) (hinv : (fderiv ℝ ι z).IsInvertible)
    (hG : ContDiff ℝ 1 G) :
    ∃ β : ℝ → Box, β 0 = z ∧ HasDerivAt β (pull ι G z) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ 1 β t ∧ ContDiffAt ℝ 1 (ι ∘ β) t ∧
        HasDerivAt (ι ∘ β) (G (ι (β t))) t := by
  obtain ⟨γ,h₀,ε,hε,hγ⟩ :=
    (hG.contDiffAt (x := ι z)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hI : Ioo (0-ε) (0+ε) ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hd : ContDiffAt ℝ 1 γ 0 := by
    have hc : ContinuousOn γ (Ioo (0-ε) (0+ε)) :=
      fun t ht => (hγ t ht).continuousAt.continuousWithinAt
    exact contDiffAt_one_iff.mpr
      ⟨_,_,hI,(ContinuousLinearMap.toSpanSingletonLIE ℝ U).continuous.comp_continuousOn
        (hG.continuous.comp_continuousOn hc),fun t ht => (hγ t ht).hasFDerivAt⟩
  obtain ⟨L,hL⟩ := hinv
  have hι : HasFDerivAt ι (L : Box →L[ℝ] U) z := by
    rw [hL]
    exact (hi.differentiableAt one_ne_zero).hasFDerivAt
  let f := hi.localInverse hι one_ne_zero
  have hβ : ContDiffAt ℝ 1 (f ∘ γ) 0 := by
    have hf : ContDiffAt ℝ 1 f (γ 0) := h₀.symm ▸ hi.to_localInverse hι one_ne_zero
    exact hf.comp 0 hd
  have hh : ι ∘ (f ∘ γ) =ᶠ[𝓝 0] γ := by
    have hr : ∀ᶠ y in 𝓝 (ι z), ι (f y) = y :=
      (hi.hasStrictFDerivAt' hι one_ne_zero).eventually_right_inverse
    rw [← h₀] at hr
    exact hd.continuousAt.eventually hr
  refine ⟨f ∘ γ,by rw [Function.comp_apply,h₀]; exact hi.localInverse_apply_image hι one_ne_zero,
    ?_,?_⟩
  · have hf : HasFDerivAt f (L.symm : U →L[ℝ] Box) (γ 0) := by
      rw [h₀]
      exact (hi.hasStrictFDerivAt' hι one_ne_zero).to_localInverse.hasFDerivAt
    rw [pull,← hL,ContinuousLinearMap.inverse_equiv,← h₀]
    exact hf.comp_hasDerivAt 0 (hγ 0 (mem_of_mem_nhds hI))
  filter_upwards [hβ.eventually (by simp),hd.eventually (by simp),hh.eventuallyEq_nhds,hI]
    with t ht hγt he ht'
  refine ⟨ht,hγt.congr_of_eventuallyEq he,?_⟩
  change HasDerivAt _ (G ((ι ∘ (f ∘ γ)) t)) _
  rw [he.eq_of_nhds]
  exact (hγ t ht').congr_of_eventuallyEq he

/-- Conservation only needs to hold near the base point. The constant
time factor allows either orientation of a short ambient segment. -/
def Conserved (ι : Box → U) (G : U → U) (e : Box → E) (z : Box) : Prop :=
  ∃ B ∈ 𝓝 z, ∀ (β : ℝ → Box) (c : ℝ), β 0 = z → MapsTo β Law.segment B →
    (∀ t ∈ Law.segment, ContDiffAt ℝ 1 β t) →
    (∀ t ∈ Law.segment, ContDiffAt ℝ 1 (ι ∘ β) t) →
    (∀ t ∈ Law.segment, HasDerivAt (ι ∘ β) (c • G (ι (β t))) t) →
      code e (β 0).1 (β 0).2 = code e (β 1).1 (β 1).2

theorem Conserved.tangent (h : Conserved ι G e z) (hi : ContDiffAt ℝ 1 ι z)
    (hinv : (fderiv ℝ ι z).IsInvertible) (hG : ContDiff ℝ 1 G) (he : ContDiffAt ℝ 1 e z) :
    fderiv ℝ (fun u : Box => code e u.1 u.2) z (pull ι G z) = 0 := by
  obtain ⟨B,hB,hc⟩ := h
  obtain ⟨β,h₀,hβ,hd⟩ := local_path hi hinv hG
  let f := fun u : Box => code e u.1 u.2
  have hf : DifferentiableAt ℝ f (β 0) := by
    rw [h₀]
    exact differentiableAt_snd.add (he.differentiableAt one_ne_zero)
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), β t ∈ B :=
    hβ.continuousAt.preimage_mem_nhds (by rwa [h₀])
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp (hm.and hd)
  have hsame : f ∘ β =ᶠ[𝓝 0] fun _ => f z := by
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨ε,hε,fun c hct => ?_⟩
    have small (t : ℝ) (ht : t ∈ Law.segment) : dist (c*t) 0 < ε := by
      rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg ht.1]
      rw [Real.dist_eq,sub_zero] at hct
      exact (mul_le_of_le_one_right (abs_nonneg c) ht.2).trans_lt hct
    let τ := fun t : ℝ => c*t
    have hdτ (t : ℝ) : ContDiffAt ℝ 1 τ t := by unfold τ; fun_prop
    have hz : (β ∘ τ) 0 = z := by simp [τ,h₀]
    have ha := hc (β ∘ τ) c hz (fun t ht => (hε' (small t ht)).1)
      (fun t ht => (hε' (small t ht)).2.1.comp t (hdτ t))
      (fun t ht => (hε' (small t ht)).2.2.1.comp t (hdτ t)) (fun t ht => by
        have hτ : HasDerivAt τ c t := by simpa [τ] using (hasDerivAt_id' t).const_mul c
        exact (hε' (small t ht)).2.2.2.scomp t hτ)
    simpa only [Function.comp_apply,τ,mul_zero,mul_one,h₀,f] using ha.symm
  have hderiv := hf.hasFDerivAt.comp_hasDerivAt 0 hβ
  rw [h₀] at hderiv
  exact hderiv.unique ((hasDerivAt_const (0:ℝ) _).congr_of_eventuallyEq hsame)

theorem flow_of_conserved (hw : IsCompact W) (hi : ∀ z ∈ W, ContDiffAt ℝ 1 ι z)
    (hinv : ∀ z ∈ W, (fderiv ℝ ι z).IsInvertible)
    (ht : Icc (0:ℝ) 1 ⊆ T) (hs : T ×ˢ R ⊆ W) (hG : ContDiff ℝ 1 G)
    (hp : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure R, 0 < (pull ι G z).1)
    (hc : Control T R e r) (he : ∀ z ∈ Icc (0:ℝ) 1 ×ˢ R, Conserved ι G e z) :
    ∃ b, Flow ι G (pull ι G) T R e b := by
  apply flow_of_pull hw hi hinv ht hs hG.continuous hp
  intro z hz
  have hz' : z ∈ W := hs ⟨ht hz.1,hz.2⟩
  exact (he z hz).tangent (hi z hz') (hinv z hz') hG (hc.smooth _ (ht hz.1) _ hz.2)

end Stability.Period.Routing.Chart.Tube
