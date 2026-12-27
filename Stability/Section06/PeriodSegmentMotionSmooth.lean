import Stability.Section06.PeriodSegmentMotionArrow

/-! A clock with values in the closed segment yields a smooth family
of affine responses. Values at three points determine the coefficients
of the forward map and of its inverse. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Pull
open Stability.Period.Section (E)
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {τ : X → ℝ} {z : X}

private theorem smooth_comp {v d : ℝ → ℝ}
    (hd : ∀ t ∈ Picard.I, HasDerivAt v (d t) t) (hc : ContinuousOn d Picard.I)
    (hτ : ContDiffAt ℝ 1 τ z) (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) :
    ContDiffAt ℝ 1 (fun x => v (τ x)) z := by
  obtain ⟨B,hB,hu⟩ := ((hτ.eventually (by simp)).and ht).exists_mem
  have h₁ : ContinuousOn τ B := fun x hx =>
    (hu x hx).1.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fderiv ℝ τ) B := fun x hx =>
    ((hu x hx).1.continuousAt_fderiv one_ne_zero).continuousWithinAt
  exact contDiffAt_one_iff.mpr
    ⟨_,B,hB,(hc.comp h₁ (fun x hx => (hu x hx).2)).smul h₂,fun x hx =>
      (hd _ (hu x hx).2).comp_hasFDerivAt x
        ((hu x hx).1.differentiableAt one_ne_zero).hasFDerivAt⟩

variable {q : Param ℝ} (hq : q.path)

theorem fixed_smooth (u : ℝ × ℝ) (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) :
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).act u) z := by
  obtain ⟨v,_,hs,he⟩ := solves hq u
  have h := Param.regular hq
  have hx : ContinuousOn (fun t => (v t).1) Picard.I :=
    HasDerivAt.continuousOn fun t ht => (hs t ht).1
  have hy : ContinuousOn (fun t => (v t).2) Picard.I :=
    HasDerivAt.continuousOn fun t ht => (hs t ht).2
  have h₁ := smooth_comp (fun t ht => (hs t ht).1)
    (((h.a.mul hx).add (h.b.mul hy)).add h.p) hτ ht
  have h₂ := smooth_comp (fun t ht => (hs t ht).2)
    (((h.c.mul hx).sub (h.a.mul hy)).add h.q) hτ ht
  exact (h₁.prodMk h₂).congr_of_eventuallyEq (ht.mono fun x hx => (he _ hx).symm)

private theorem coefficients (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) :
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).p) z ∧
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).q) z ∧
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).a) z ∧
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).b) z ∧
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).c) z ∧
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).d) z := by
  have h₀ := fixed_smooth hq (0,0) hτ ht
  have h₁ := fixed_smooth hq (1,0) hτ ht
  have h₂ := fixed_smooth hq (0,1) hτ ht
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [Arrow.act] using h₀.fst
  · simpa [Arrow.act] using h₀.snd
  · simpa [Arrow.act] using h₁.fst.sub h₀.fst
  · simpa [Arrow.act] using h₂.fst.sub h₀.fst
  · simpa [Arrow.act] using h₁.snd.sub h₀.snd
  · simpa [Arrow.act] using h₂.snd.sub h₀.snd

theorem act_smooth {v : X → ℝ × ℝ} (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).act (v x)) z := by
  obtain ⟨hp,hq,ha,hb,hc,hd⟩ := coefficients hq hτ ht
  exact ((hp.add (ha.mul hv.fst)).add (hb.mul hv.snd)).prodMk
    ((hq.add (hc.mul hv.fst)).add (hd.mul hv.snd))

theorem undo_smooth {v : X → ℝ × ℝ} (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun x => (arrow hq (τ x)).undo (v x)) z := by
  obtain ⟨hp,hq,ha,hb,hc,hd⟩ := coefficients hq hτ ht
  exact ((hd.mul (hv.fst.sub hp)).sub (hb.mul (hv.snd.sub hq))).prodMk
    ((ha.mul (hv.snd.sub hq)).sub (hc.mul (hv.fst.sub hp)))

theorem response_smooth {A : E ≃ ℝ × ℝ} (ha : ContDiff ℝ 1 A)
    {v : X → E} (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun x => response hq A (τ x) (v x)) z :=
  act_smooth hq hτ ht (ha.contDiffAt.comp z hv)

theorem inverse_smooth {A : E ≃ ℝ × ℝ} (ha : ContDiff ℝ 1 A.symm)
    {v : X → ℝ × ℝ} (hτ : ContDiffAt ℝ 1 τ z)
    (ht : ∀ᶠ x in 𝓝 z, τ x ∈ Picard.I) (hv : ContDiffAt ℝ 1 v z) :
    ContDiffAt ℝ 1 (fun x => (response hq A (τ x)).symm (v x)) z :=
  ha.contDiffAt.comp z (undo_smooth hq hτ ht hv)

end Stability.Period.Routing.Chart.Tube.Motion
