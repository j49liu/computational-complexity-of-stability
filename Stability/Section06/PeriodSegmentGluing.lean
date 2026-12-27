import Mathlib

/-! # Gluing germs along a compact family of charts

Each index prescribes a formula near its image. Several indices can
have the same image, as happens at the ends of the wire charts. First
find a closed neighborhood on which one formula gives every prescribed
germ. Then select a formula from a finite cover by these neighborhoods.
-/
namespace Stability.Period.Routing.Chart.Segment
open Set Filter Topology

variable {ι X α : Type*} [TopologicalSpace ι] [TopologicalSpace X] [T3Space X]
  {K : Set ι} {e : ι → X} {F : ι → X → α}

/-- Compactness keeps the images of all incompatible indices away
from the chosen point, even if the parametrization is noninjective. -/
private theorem closed_germ (hk : IsCompact K) (he : ContinuousOn e K)
    (hl : ∀ i ∈ K, ∀ᶠ j in 𝓝[K] i, F i =ᶠ[𝓝 (e j)] F j)
    (hf : ∀ i ∈ K, ∀ j ∈ K, e i = e j → F i =ᶠ[𝓝 (e j)] F j) (i : K) :
    ∃ C ∈ 𝓝 (e i), IsClosed C ∧ ∀ j ∈ K, e j ∈ C → F i =ᶠ[𝓝 (e j)] F j := by
  let G := {j | j ∈ K → F i =ᶠ[𝓝 (e j)] F j}
  have fiber (j : ι) (hj : j ∈ K) (hij : e i = e j) : j ∈ interior G := by
    have h₀ := (hf i i.property j hj hij).eventuallyEq_nhds
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ k in 𝓝 j, k ∈ K → F i =ᶠ[𝓝 (e k)] F k
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [(he j hj).eventually h₀,hl j hj] with k h₁ h₂
    exact h₁.trans h₂
  have bad := (hk.inter_right (isOpen_interior (s:=G)).isClosed_compl).image_of_continuousOn
    (he.mono inter_subset_left)
  have far : e i ∉ e '' (K ∩ (interior G)ᶜ) := by
    rintro ⟨j,⟨hj,hg⟩,heq⟩
    exact hg (fiber j hj heq.symm)
  obtain ⟨C,hC,hc,hs⟩ := exists_mem_nhds_isClosed_subset (bad.isClosed.compl_mem_nhds far)
  refine ⟨C,hC,hc,fun j hj h => ?_⟩
  have hg : j ∈ interior G := by
    by_contra hn
    exact hs h ⟨j,⟨hj,hn⟩,rfl⟩
  exact (show j ∈ G from interior_subset hg) hj

/-- Compatible local formulas on a compact parameter set extend to
one ambient function. No topology on the target is required. -/
theorem glue_germs [Nonempty α] (hk : IsCompact K) (he : ContinuousOn e K)
    (hl : ∀ i ∈ K, ∀ᶠ j in 𝓝[K] i, F i =ᶠ[𝓝 (e j)] F j)
    (hf : ∀ i ∈ K, ∀ j ∈ K, e i = e j → F i =ᶠ[𝓝 (e j)] F j) :
    ∃ g : X → α, ∀ i ∈ K, g =ᶠ[𝓝 (e i)] F i := by
  classical
  choose C hC hc agree using closed_germ hk he hl hf
  have cover : e '' K ⊆ ⋃ i : K, interior (C i) := by
    rintro _ ⟨i,hi,rfl⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_interior_iff_mem_nhds.mpr (hC ⟨i,hi⟩)⟩
  obtain ⟨s,hs⟩ := (hk.image_of_continuousOn he).elim_finite_subcover
    (fun i => interior (C i)) (fun _ => isOpen_interior) cover
  let g (x : X) := if h : ∃ i ∈ s, x ∈ C i then F h.choose x else Classical.ofNonempty
  refine ⟨g,fun j hj => ?_⟩
  have near : ∀ᶠ x in 𝓝 (e j), ∀ i ∈ s, x ∈ C i → F i x = F j x := by
    apply (eventually_all_finset s).mpr
    intro i _
    by_cases h : e j ∈ C i
    · filter_upwards [agree i j hj h] with x hx
      exact fun _ => hx
    filter_upwards [(hc i).compl_mem_nhds h] with x hx
    exact fun hx' => (hx hx').elim
  obtain ⟨i,hi,hj'⟩ := mem_iUnion₂.mp (hs (mem_image_of_mem e hj))
  filter_upwards [near,mem_interior_iff_mem_nhds.mp hj'] with x hx hxi
  have h : ∃ k ∈ s, x ∈ C k := ⟨i,hi,hxi⟩
  simp only [g,dite_eq_left h]
  exact hx h.choose h.choose_spec.1 h.choose_spec.2

end Stability.Period.Routing.Chart.Segment
