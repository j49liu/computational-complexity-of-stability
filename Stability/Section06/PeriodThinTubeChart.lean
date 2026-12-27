import Stability.Section06.PeriodThinTube

/-! # Smooth coordinate charts for thin tubes -/

noncomputable section

namespace Stability.Period.Routing.Chart
open Filter Set Topology Stability.Period.Routing.Cross Tube
open Stability.Period.Section (E)
open scoped ContDiff

section RegularChart

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set X} {f : X → Y}

theorem regular_open_map (hs : IsOpen S) (hc : ∀ z ∈ S, ContDiffAt ℝ 1 f z)
    (hr : ∀ z ∈ S, (fderiv ℝ f z).IsInvertible) : IsOpenMap (S.domRestrict f) := by
  apply IsOpenMap.of_nhds_le
  intro z
  obtain ⟨A,hA⟩ := hr z z.property
  have hd : HasStrictFDerivAt f (A : X →L[ℝ] Y) z.val := by
    rw [hA]
    exact (hc z z.property).hasStrictFDerivAt one_ne_zero
  change 𝓝 (f z.val) ≤ map (f ∘ Subtype.val) (𝓝 z)
  rw [← Filter.map_map,map_nhds_subtype_val,nhdsWithin_eq_nhds.mpr (hs.mem_nhds z.property),
    hd.map_nhds_eq_of_equiv]

/-- The forward coordinate map is the original parametrization, and the
chart's target is exactly its image of the chosen open parameter set. -/
def regularChart (hs : IsOpen S) (hc : ∀ z ∈ S, ContDiffAt ℝ 1 f z)
    (hr : ∀ z ∈ S, (fderiv ℝ f z).IsInvertible) (hi : InjOn f S) :
    OpenPartialHomeomorph X Y :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f S)
    (fun z hz => (hc z hz).continuousAt.continuousWithinAt) (regular_open_map hs hc hr) hs

theorem regularChart_inverse (e : OpenPartialHomeomorph X Y)
    {n : ℕ∞ω} (hn : n ≠ 0) (hc : ∀ z ∈ e.source, ContDiffAt ℝ n e z)
    (hr : ∀ z ∈ e.source, (fderiv ℝ e z).IsInvertible) {u : Y} (hu : u ∈ e.target) :
    ContDiffAt ℝ n e.symm u ∧
      HasFDerivAt e.symm (fderiv ℝ e (e.symm u)).inverse u := by
  obtain ⟨A,hA⟩ := hr _ (e.map_target hu)
  have h := hc _ (e.map_target hu)
  have hd : HasFDerivAt e (A : X →L[ℝ] Y) (e.symm u) := by
    rw [hA]
    exact (h.differentiableAt hn).hasFDerivAt
  refine ⟨e.contDiffAt_symm hu hd h,?_⟩
  rw [← hA,ContinuousLinearMap.inverse_equiv]
  exact e.hasFDerivAt_symm hu hd

end RegularChart

def openTube (ε : ℝ) : Set Box := Ioo (-ε) (1+ε) ×ˢ Metric.ball (0:E) ε

theorem openTube_open (ε : ℝ) : IsOpen (openTube ε) :=
  isOpen_Ioo.prod Metric.isOpen_ball

theorem openTube_subset_collarTube {ε : ℝ} : openTube ε ⊆ collarTube ε :=
  Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall

theorem collarTube_subset_openTube {ε δ : ℝ} (h : ε < δ) : collarTube ε ⊆ openTube δ :=
  Set.prod_mono (Icc_subset_Ioo (neg_lt_neg h) (add_lt_add_right h _))
    (Metric.closedBall_subset_ball h)


variable {ι : Type*} {f : ι → Box → U} {B : ι → Set U} {ε : ℝ}

/-- The smooth parametrizations and their disjoint physical domains. -/
structure TubeCharts (f : ι → Box → U) (B : ι → Set U) (ε : ℝ) where
  chart : ι → OpenPartialHomeomorph Box U
  forward : ∀ i, ⇑(chart i) = f i
  source : ∀ i, (chart i).source = openTube ε
  target : ∀ i, (chart i).target = f i '' openTube ε
  smooth : ∀ i, ∀ z ∈ (chart i).source, ContDiffAt ℝ ∞ (chart i) z
  regular : ∀ i, ∀ z ∈ (chart i).source, (fderiv ℝ (chart i) z).IsInvertible
  disjoint : Pairwise fun i j => Disjoint (chart i).target (chart j).target
  avoid : ∀ i, Disjoint (chart i).target (B i)

theorem TubeCharts.inverse (c : TubeCharts f B ε) (i : ι) {u : U} (hu : u ∈ (c.chart i).target) :
    ContDiffAt ℝ ∞ (c.chart i).symm u ∧
      HasFDerivAt (c.chart i).symm (fderiv ℝ (f i) ((c.chart i).symm u)).inverse u := by
  rw [← c.forward i]
  exact regularChart_inverse _ (by simp) (c.smooth i) (c.regular i) hu

theorem TubeCharts.closed_embedding (c : TubeCharts f B ε) (i : ι) {δ : ℝ} (h : δ < ε) :
    IsClosedEmbedding ((collarTube δ).domRestrict (f i)) := by
  have hk : IsCompact (collarTube δ) := isCompact_Icc.prod (isCompact_closedBall _ _)
  let : CompactSpace (collarTube δ) := isCompact_iff_compactSpace.mp hk
  have hs : collarTube δ ⊆ (c.chart i).source := by
    rw [c.source]
    exact collarTube_subset_openTube h
  rw [← c.forward i]
  exact (continuousOn_iff_continuous_domRestrict.mp ((c.chart i).continuousOn.mono hs)).isClosedEmbedding
    (injOn_iff_injective.mp ((c.chart i).injOn.mono hs))

theorem TubeCharts.compact_image (c : TubeCharts f B ε) (i : ι) {δ : ℝ} (h : δ < ε) :
    IsCompact (f i '' collarTube δ) ∧ f i '' collarTube δ ⊆ (c.chart i).target := by
  have hk : IsCompact (collarTube δ) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : collarTube δ ⊆ (c.chart i).source := by
    rw [c.source]
    exact collarTube_subset_openTube h
  rw [← c.forward i]
  exact ⟨hk.image_of_continuousOn ((c.chart i).continuousOn.mono hs),
    ((c.chart i).mapsTo.mono_left hs).image_subset⟩

/-- One common width yields smooth tube charts. Each parametrization
only has to be smooth in a neighborhood of the compact center axis. -/
theorem thin_tube_charts [Finite ι]
    (hc : ∀ i, ∀ᶠ z in 𝓝ˢ axis, ContDiffAt ℝ ∞ (f i) z)
    (hr : ∀ i, ∀ s ∈ Icc (0:ℝ) 1, (fderiv ℝ (f i) (s,0)).IsInvertible)
    (hi : ∀ i, InjOn (fun s => f i (s,0)) (Icc (0:ℝ) 1))
    (hd : Pairwise fun i j => Disjoint (f i '' axis) (f j '' axis))
    (hb : ∀ i, IsClosed (B i)) (ha : ∀ i, Disjoint (f i '' axis) (B i)) :
    ∃ ε > 0, Nonempty (TubeCharts f B ε) := by
  have hc₁ (i : ι) : ∀ s ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (f i) (s,0) := by
    exact axis_iff.mp (fun z hz => ((hc i).self_of_nhdsSet z hz).of_le (by simp))
  obtain ⟨δ,hδ,h⟩ := thin_tubes hc₁ hr hi hd hb ha
  have hm : {z | ∀ i, ContDiffAt ℝ ∞ (f i) z} ∈ 𝓝ˢ axis := eventually_all.mpr hc
  obtain ⟨η,hη,hs⟩ := collarTube_subset hm
  obtain ⟨ε,hε,he⟩ := exists_between (lt_min hδ hη)
  have hsub {r : ℝ} (hr : ε < r) : openTube ε ⊆ collarTube r :=
    openTube_subset_collarTube.trans
      ((collarTube_subset_openTube hr).trans openTube_subset_collarTube)
  obtain ⟨hf,hd',ha'⟩ := h _ (hsub (lt_min_iff.mp he).1)
  let e (i : ι) : OpenPartialHomeomorph Box U := regularChart (openTube_open ε)
    (fun z hz => ((hf i).2 z hz).1) (fun z hz => ((hf i).2 z hz).2) (hf i).1
  refine ⟨ε,hε,⟨⟨e,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,hd',ha'⟩⟩⟩
  · exact fun i z hz => hs (hsub (lt_min_iff.mp he).2 hz) i
  · exact fun i z hz => ((hf i).2 z hz).2

end Stability.Period.Routing.Chart

