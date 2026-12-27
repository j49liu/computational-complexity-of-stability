import Stability.Section06.PeriodSegmentAperture

/-! # The rim stays outside the closure of the active region

The closed square still fits strictly inside the success disk. A finite
union of compact site cylinders and closed passages contains the closure
of the active region and misses the rim. -/
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b} (v : WireEmbedding p f R η)

theorem closure_active (hw : Width b R η) :
    closure v.active ⊆
      (⋃ i, v.atSite i '' (Icc (-(1:ℝ)/32) (1/32) ×ˢ closedBall (0:E) (3*η/4))) ∪
        ⋃ j, v.embed j '' (Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j))) := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  apply closure_minimal
  · rintro u (hu|hu)
    · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hu
      exact Or.inl (mem_iUnion.mpr ⟨i,z,⟨Ioo_subset_Icc_self hz.1,
        ball_subset_closedBall hz.2⟩,rfl⟩)
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
    have hr : 2*η/5/2 < η/2 := by linarith [hw.positive]
    exact Or.inr (mem_iUnion.mpr ⟨j,z,⟨Ioo_subset_Icc_self hz.1,
      subset_closure ⟨hz.2.1.trans hr,hz.2.2.trans hr⟩⟩,rfl⟩)
  apply IsCompact.isClosed
  refine IsCompact.union (isCompact_iUnion fun i =>
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image (v.atSite_smooth i).continuous)
    (isCompact_iUnion fun j => ?_)
  have hc : IsCompact (closure (port R η ((wireGraph p f).action j))) :=
    (isCompact_closedBall (0:E) (η/2)).of_isClosed_subset isClosed_closure
      (fun _ hz => mem_closedBall_zero_iff.mpr (closed_port_bound hz))
  exact (isCompact_Icc.prod hc).image_of_continuousOn fun z hz =>
    (v.smooth j z hz.2).continuousAt.continuousWithinAt

theorem closure_marker (hi : v.Isolated) (hw : Width b R η) (ht : η < 1/4)
    (i : p.Q) {δ : ℚ} (hδ : 0 < δ) (h : η = (δ:ℝ)) {u : U} (hu : u ∈ closure v.active) :
    (v.marker i δ hδ).Q u ≠ 0 := by
  rcases v.closure_active hw hu with hs|hs
  · obtain ⟨k,⟨t,x⟩,hz,rfl⟩ := mem_iUnion.mp hs
    intro hq
    obtain ⟨hr,he⟩ := ((v.marker i δ hδ).vanishes _).mp hq
    have ht' := he
    rw [v.marker_center] at ht'
    change t = 0 at ht'
    subst t
    have hn : ‖x‖ ≤ 3*η/4 := mem_closedBall_zero_iff.mp hz.2
    have hk : k = i := v.marker_only i hδ h ht (by linarith [hw.positive]) ⟨hr.le,he⟩
    subst k
    have hb (a : Fin 2) : (x a)^2 ≤ (3*η/4)^2 := by
      rw [sq_le_sq]
      exact ((norm_le_pi_norm x a).trans hn).trans (le_abs_self _)
    rw [Success.radiusSq,v.marker_center] at hr
    simp [atSite,horizontal,siteCenter] at hr
    linarith [hb 0,hb 1,v.marker_radius i hδ h]
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hs
  exact v.marker_passage hi hw ht i hδ h j z hz

end Stability.Period.Routing.Chart.Segment.WireEmbedding
