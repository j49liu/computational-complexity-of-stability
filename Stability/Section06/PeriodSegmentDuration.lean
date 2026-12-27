import Stability.Section06.PeriodSegmentTube

/-! # Uniform lower bounds on the time of exact lifts

The inverse coordinates lie in the compact core. On this whole
set the pulled back field is bounded. Its longitudinal coordinate
has to increase from zero to one during each passage. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E Control code)
open Stability.Period.Routing.Chart.Tube (Box Flow)

variable {b : ℕ} {R η : ℝ} {N : Set U} {G : U → U} {e : Move b} {u v : Bool → Word b}
namespace Passage
variable {s t : Site N R η} (p : Passage G e s t)

theorem timed (h : Width b R η) :
    ∃ δ > 0, ∀ u v, Matches e u v →
      ∃ (D : ℝ) (γ : ℝ → U), δ ≤ D ∧ D ≤ 1/p.speed ∧
        γ 0 = s.place h u ∧ γ D = t.place h v ∧ ∀ a ∈ Icc 0 D,
          HasDerivAt γ (G (γ a)) a ∧ γ a ∈ p.interior ∧
          ∃ z ∈ Icc (0:ℝ) 1 ×ˢ core R η e, γ a = p.embed z ∧
            code p.err z.1 z.2 = encode R u := by
  have hc : ContinuousOn (fun z => (p.field z).1) (Icc (0:ℝ) 1 ×ˢ core R η e) :=
    p.flow.regular.fst.mono (Set.prod_mono p.flow.whole (h.inside _))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod compact_core).exists_bound_of_continuousOn hc
  let L := max M 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨1/L,by positivity,fun u v hm => ?_⟩
  have ha := (h.margin hm).trans (h.inside e)
  obtain ⟨X,D,hD,hb,h₀,h₁,hr⟩ := p.control.passage p.flow.whole ha p.flow.regular
    p.flow.positive p.flow.speed p.flow.tangent
  have ht (a) (ha : a ∈ Icc 0 D) : X a ∈ Icc (0:ℝ) 1 ×ˢ core R η e :=
    ⟨(hr a ha).1.1,h.margin hm (mem_closedBall.mpr ((hr a ha).2.1.le.trans
      (half_le_self p.control.radius.le)))⟩
  refine ⟨D,p.embed ∘ X,?_,hb,?_,?_,?_⟩
  · have hd (a) (ha : a ∈ Icc 0 D) :
        HasDerivAt (fun r => (X r).1) (p.field (X a)).1 a :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt a (hr a ha).2.2.2
    have bound (a) (ha : a ∈ Icc 0 D) : ‖deriv (fun r => (X r).1) a‖ ≤ L := by
      rw [(hd a ha).deriv]
      exact (hM _ (ht a ha)).trans (le_max_left ..)
    have hm' := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun a ha => (hd a ha).differentiableAt) bound (convex_Icc _ _)
      (left_mem_Icc.mpr hD.le) (right_mem_Icc.mpr hD.le)
    apply (div_le_iff₀' hl).mpr
    simpa only [h₀,h₁,sub_zero,norm_one,Real.norm_eq_abs,abs_of_pos hD] using hm'
  · obtain ⟨hz,_,hc',_⟩ := hr 0 (left_mem_Icc.mpr hD.le)
    rw [h₀] at hc'
    obtain ⟨he,hf⟩ := p.start _ hz.2
    rw [Function.comp_apply,show X 0 = (0,(X 0).2) from Prod.ext h₀ rfl,he]
    exact s.at_place h (section_mem h.positive hz.2.1) (hf.trans hc')
  · obtain ⟨hz,_,hc',_⟩ := hr D (right_mem_Icc.mpr hD.le)
    rw [h₁] at hc'
    obtain ⟨he,hf⟩ := p.finish _ hz.2
    rw [hc',step h.large hm] at hf
    rw [Function.comp_apply,show X D = (1,(X D).2) from Prod.ext h₁ rfl,he]
    exact t.at_place h (section_mem h.positive hz.2.2) hf
  intro a ha
  obtain ⟨hz,_,he,hd⟩ := hr a ha
  refine ⟨?_,⟨X a,ht a ha,rfl⟩,X a,ht a ha,rfl,he⟩
  rw [Function.comp_apply,← p.flow.push _ hz]
  exact (p.flow.smooth _ hz).hasFDerivAt.comp_hasDerivAt a hd

end Passage
end Stability.Period.Routing.Chart.Segment
