import Stability.Section06.PeriodSegmentGluing

/-! # Gluing a finite family of chart prescriptions

Use the disjoint union of the parameter sets as the compact index
space. Its topology tests local agreement within one chart at a time.
Agreement across charts is needed only over coincident image points. -/
namespace Stability.Period.Routing.Chart.Segment
open Set Filter Topology

theorem glue_finite {J ι X α : Type} [Finite J] [TopologicalSpace ι]
    [TopologicalSpace X] [T3Space X] [Nonempty α]
    (K : J → Set ι) (e : J → ι → X) (F : J → ι → X → α)
    (hk : ∀ j, IsCompact (K j)) (he : ∀ j, ContinuousOn (e j) (K j))
    (hl : ∀ j, ∀ z ∈ K j, ∀ᶠ w in 𝓝 z, w ∈ K j → F j z =ᶠ[𝓝 (e j w)] F j w)
    (hf : ∀ j, ∀ z ∈ K j, ∀ k, ∀ w ∈ K k, e j z = e k w → F j z =ᶠ[𝓝 (e k w)] F k w) :
    ∃ g : X → α, ∀ j, ∀ z ∈ K j, g =ᶠ[𝓝 (e j z)] F j z := by
  let S : Set (Σ _ : J, ι) := univ.sigma K
  let p := fun u : (Σ _ : J, ι) => e u.1 u.2
  let A := fun u : (Σ _ : J, ι) => F u.1 u.2
  have hs : IsCompact S := Set.isCompact_sigma (finite_univ (α:=J)) (fun j _ => hk j)
  have nh (j : J) (z : ι) : 𝓝[S] ⟨j,z⟩ = map (Sigma.mk j) (𝓝[K j] z) := by
    have h : (Sigma.mk j) ⁻¹' S = K j := by
      ext x
      exact ⟨fun hx => hx.2,fun hx => ⟨mem_univ j,hx⟩⟩
    rw [← IsOpenEmbedding.sigmaMk.map_nhdsWithin_preimage_eq S z,h]
  have hp : ContinuousOn p S := by
    rintro ⟨j,z⟩ hz
    rw [ContinuousWithinAt,nh,tendsto_map'_iff]
    exact he j z hz.2
  have ha : ∀ u ∈ S, ∀ᶠ v in 𝓝[S] u, A u =ᶠ[𝓝 (p v)] A v := by
    rintro ⟨j,z⟩ hz
    rw [nh,eventually_map]
    exact eventually_nhdsWithin_iff.mpr (hl j z hz.2)
  obtain ⟨g,hg⟩ := glue_germs hs hp ha
    (fun u hu v hv => hf u.1 u.2 hu.2 v.1 v.2 hv.2)
  exact ⟨g,fun j z hz => hg ⟨j,z⟩ ⟨mem_univ j,hz⟩⟩

end Stability.Period.Routing.Chart.Segment
