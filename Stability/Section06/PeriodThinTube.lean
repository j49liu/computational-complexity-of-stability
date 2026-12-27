import Stability.Section06.PeriodTubeJet

/-! # Thin tubes about disjoint regular center arcs -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

section Compact
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f g : X → Y}

/-- A relation holding locally at every pair of points of the compact set
holds for all pairs in a single neighborhood. -/
theorem compact_pairs (hK : IsCompact K) {P : X → X → Prop}
    (hp : ∀ x ∈ K, ∀ y ∈ K, ∀ᶠ z : X × X in 𝓝 (x,y), P z.1 z.2) :
    ∀ᶠ S in (𝓝ˢ K).smallSets, ∀ x ∈ S, ∀ y ∈ S, P x y := by
  have h : {z : X × X | P z.1 z.2} ∈ 𝓝ˢ K ×ˢ 𝓝ˢ K := by
    refine hK.mem_nhdsSet_prod_of_forall fun x hx =>
      hK.mem_prod_nhdsSet_of_forall fun y hy => ?_
    rw [← nhds_prod_eq]
    exact hp x hx y hy
  obtain ⟨s,hs,t,ht,hst⟩ := Filter.mem_prod_iff.mp h
  exact eventually_smallSets.mpr ⟨s ∩ t,inter_mem hs ht,fun _ h x hx y hy =>
    hst (show (x,y) ∈ s ×ˢ t from ⟨(h hx).1,(h hy).2⟩)⟩

private theorem separate_near {x y : X}
    (hx : ContinuousAt f x) (hy : ContinuousAt g y) (h : f x ≠ g y) :
    ∀ᶠ z : X × X in 𝓝 (x,y), f z.1 ≠ g z.2 := by
  have hc : ContinuousAt (Prod.map f g) (x,y) := hx.prodMap hy
  have ho : IsOpen {z : Y × Y | z.1 = z.2}ᶜ :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl
  exact hc.preimage_mem_nhds (ho.mem_nhds h)

/-- Local injectivity controls the diagonal. Continuity and injectivity
on the compact set separate pairs off the diagonal. -/
theorem compact_injOn (hK : IsCompact K) (hc : ∀ x ∈ K, ContinuousAt f x)
    (hi : InjOn f K) (hl : ∀ x ∈ K, ∃ S ∈ 𝓝 x, InjOn f S) :
    ∀ᶠ S in (𝓝ˢ K).smallSets, InjOn f S := by
  suffices h : ∀ᶠ S in (𝓝ˢ K).smallSets, ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y from
    h.mono fun _ hs _ hx _ hy => hs _ hx _ hy
  apply compact_pairs hK
  intro x hx y hy
  by_cases he : f x = f y
  · obtain rfl := hi hx hy he
    obtain ⟨S,hS,hf⟩ := hl x hx
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hS hS] with z hz
    exact hf hz.1 hz.2
  · filter_upwards [separate_near (hc _ hx) (hc _ hy) he] with z hz
    exact fun h => (hz h).elim

theorem compact_disjoint_images (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContinuousAt f x) (hg : ∀ x ∈ K, ContinuousAt g x)
    (hd : Disjoint (f '' K) (g '' K)) :
    ∀ᶠ S in (𝓝ˢ K).smallSets, Disjoint (f '' S) (g '' S) := by
  apply Filter.Eventually.mono (compact_pairs hK (P := fun x y => f x ≠ g y) ?_)
  · exact fun _ h => disjoint_image_image h
  · intro x hx y hy
    apply separate_near (hf _ hx) (hg _ hy)
    exact fun he => disjoint_left.mp hd (mem_image_of_mem f hx) ⟨y,hy,he.symm⟩

end Compact

section Regular

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} {f : X → Y}

/-- An injective regular parametrization of a compact set remains injective
and regular on a neighborhood. Only local C¹ data on the set are needed. -/
theorem compact_regular_injOn (hK : IsCompact K)
    (hc : ∀ x ∈ K, ContDiffAt ℝ 1 f x)
    (hr : ∀ x ∈ K, (fderiv ℝ f x).IsInvertible) (hi : InjOn f K) :
    ∀ᶠ S in (𝓝ˢ K).smallSets, InjOn f S ∧
      ∀ x ∈ S, ContDiffAt ℝ 1 f x ∧ (fderiv ℝ f x).IsInvertible := by
  refine Filter.Eventually.and
    (compact_injOn hK (fun x hx => (hc x hx).continuousAt) hi ?_) ?_
  · intro x hx
    obtain ⟨A,hA⟩ := hr x hx
    have hd : HasStrictFDerivAt f (A : X →L[ℝ] Y) x := by
      rw [hA]
      exact (hc x hx).hasStrictFDerivAt one_ne_zero
    let e := hd.toOpenPartialHomeomorph f
    exact ⟨e.source,e.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source,e.injOn⟩
  · refine eventually_smallSets.mpr ⟨{x | ContDiffAt ℝ 1 f x ∧
      (fderiv ℝ f x).IsInvertible},?_,fun _ hs _ hx => hs hx⟩
    refine mem_nhdsSet_iff_forall.mpr fun x hx => ?_
    exact ((hc x hx).eventually (by simp)).and
      (((hc x hx).continuousAt_fderiv one_ne_zero).eventually (hr x hx).eventually_nhds)

end Regular

/-- The compact center segment, in parameter space. -/
def axis : Set Box := Icc (0:ℝ) 1 ×ˢ ({0} : Set E)

theorem axis_compact : IsCompact axis := isCompact_Icc.prod isCompact_singleton

/-- A tube with extra space beyond both endpoints. -/
def collarTube (ε : ℝ) : Set Box := Icc (-ε) (1+ε) ×ˢ Metric.closedBall (0:E) ε

theorem collarTube_subset {S : Set Box} (h : S ∈ 𝓝ˢ axis) :
    ∃ ε > 0, collarTube ε ⊆ S := by
  obtain ⟨V,hV,ha,hs⟩ := mem_nhdsSet_iff_exists.mp h
  obtain ⟨ε,hε,ht⟩ := axis_compact.exists_cthickening_subset_open hV ha
  refine ⟨ε,hε,?_⟩
  rintro ⟨s,u⟩ ⟨⟨hl,hr⟩,hu⟩
  change -ε ≤ s at hl
  change s ≤ 1+ε at hr
  let t := max 0 (min s 1)
  have ht' : t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have he : dist s t ≤ ε := by
    rw [Real.dist_eq,abs_le]
    unfold t
    constructor
    · rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
      exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    · rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
      exact le_max_of_le_right (le_min (by linarith) (by linarith))
  apply hs
  apply ht
  refine Metric.mem_cthickening_of_dist_le _ (t,0) _ _ ⟨ht',rfl⟩ ?_
  rw [Prod.dist_eq]
  exact max_le he hu


theorem axis_iff {P : Box → Prop} :
    (∀ z ∈ axis, P z) ↔ ∀ s ∈ Icc (0:ℝ) 1, P (s,0) := by
  refine ⟨fun h s hs => h (s,0) ⟨hs,rfl⟩,?_⟩
  rintro h ⟨s,v⟩ ⟨hs,hv⟩
  change v = 0 at hv
  exact hv.symm ▸ h s hs

theorem axis_injOn {f : Box → U}
    (h : InjOn (fun s => f (s,0)) (Icc (0:ℝ) 1)) : InjOn f axis := by
  rintro ⟨s,v⟩ ⟨hs,hv⟩ ⟨t,w⟩ ⟨ht,hw⟩
  change v = 0 at hv
  change w = 0 at hw
  subst v w
  exact fun he => Prod.ext (h hs ht he) rfl

theorem tube_subset_collarTube {ε : ℝ} (hε : 0 ≤ ε) :
    Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:E) ε ⊆ collarTube ε := by
  exact Set.prod_mono (Icc_subset_Icc (neg_nonpos.mpr hε) (le_add_of_nonneg_right hε))
    Subset.rfl

theorem thin_tube {f : Box → U}
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 f (s,0))
    (hr : ∀ s ∈ Icc (0:ℝ) 1, (fderiv ℝ f (s,0)).IsInvertible)
    (hi : InjOn (fun s => f (s,0)) (Icc (0:ℝ) 1)) :
    ∃ ε > 0, InjOn f (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:E) ε) ∧
      ∀ z ∈ Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:E) ε,
        ContDiffAt ℝ 1 f z ∧ (fderiv ℝ f z).IsInvertible := by
  obtain ⟨S,hS,h⟩ := eventually_smallSets.mp (compact_regular_injOn axis_compact
    (axis_iff.mpr hc) (axis_iff.mpr hr) (axis_injOn hi))
  obtain ⟨ε,hε,he⟩ := collarTube_subset hS
  exact ⟨ε,hε,h _ ((tube_subset_collarTube hε.le).trans he)⟩

/-- A single positive thickness works for a finite family. The tubes can
be extended in time and each tube can avoid its own closed obstacles. -/
theorem thin_tubes {ι : Type*} [Finite ι] {f : ι → Box → U} {B : ι → Set U}
    (hc : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (f i) (s,0))
    (hr : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, (fderiv ℝ (f i) (s,0)).IsInvertible)
    (hi : ∀ i, InjOn (fun s => f i (s,0)) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (f i '' axis) (f j '' axis))
    (hb : ∀ i, IsClosed (B i)) (ha : ∀ i, Disjoint (f i '' axis) (B i)) :
    ∃ ε > 0, ∀ S ⊆ collarTube ε,
      (∀ i, InjOn (f i) S ∧
        ∀ z ∈ S, ContDiffAt ℝ 1 (f i) z ∧ (fderiv ℝ (f i) z).IsInvertible) ∧
      (Pairwise fun i j => Disjoint (f i '' S) (f j '' S)) ∧
      ∀ i, Disjoint (f i '' S) (B i) := by
  have hc' (i : ι) : ∀ z ∈ axis, ContDiffAt ℝ 1 (f i) z := axis_iff.mpr (hc i)
  have ht (i : ι) : ∀ z ∈ axis, ContinuousAt (f i) z :=
    fun z hz => (hc' i z hz).continuousAt
  have h₁ := eventually_all.mpr fun i => compact_regular_injOn axis_compact
    (hc' i) (axis_iff.mpr (hr i)) (axis_injOn (hi i))
  have h₂ : ∀ᶠ S in (𝓝ˢ axis).smallSets,
      ∀ i j, i ≠ j → Disjoint (f i '' S) (f j '' S) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ hh => (hh h).elim
    exact (compact_disjoint_images axis_compact (ht i) (ht j) (hd h)).mono
      fun _ hs _ => hs
  have h₃ : ∀ᶠ S in (𝓝ˢ axis).smallSets, ∀ i, Disjoint (f i '' S) (B i) := by
    refine eventually_all.mpr fun i => ?_
    have hpre : (f i) ⁻¹' (B i)ᶜ ∈ 𝓝ˢ axis := by
      refine mem_nhdsSet_iff_forall.mpr fun z hz => (ht i z hz).preimage_mem_nhds
        ((hb i).isOpen_compl.mem_nhds ?_)
      exact disjoint_left.mp (ha i) (mem_image_of_mem _ hz)
    filter_upwards [eventually_smallSets_subset.mpr hpre] with S hs
    exact disjoint_image_left.mpr (disjoint_left.mpr fun _ hx => hs hx)
  obtain ⟨V,hV,h⟩ := eventually_smallSets.mp (h₁.and (h₂.and h₃))
  obtain ⟨ε,hε,he⟩ := collarTube_subset hV
  refine ⟨ε,hε,fun S hS => ?_⟩
  obtain ⟨hreg,hsep,havo⟩ := h S (hS.trans he)
  exact ⟨hreg,fun _ _ hne => hsep _ _ hne,havo⟩

end Stability.Period.Routing.Chart

