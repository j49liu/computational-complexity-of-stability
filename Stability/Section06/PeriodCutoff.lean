import Stability.Section06.PeriodPlane

/-! Compact extension of the free scalar data.
A smooth cutoff equals one on a neighborhood of the given compact. -/
noncomputable section
namespace Stability.Period.Routing
open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped Convolution Pointwise
variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

theorem cutoff (hk : IsCompact K) {f : Point ι → ℝ}
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ g, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] g := by
  let U := {x | ContDiffAt ℝ 1 f x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 1 f x from hx).eventually (by simp)
  obtain ⟨V,hV,hKV,hVU,hc⟩ := exists_open_between_and_isCompact_closure hk ho
    (show K ⊆ U from fun _ hx => hf _ hx)
  obtain ⟨W,hW,hKW,hWV,_⟩ := exists_open_between_and_isCompact_closure hk hV hKV
  obtain ⟨b,hb,_,hz,he⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1)
    hV.isClosed_compl (isClosed_closure (s := W))
    (disjoint_left.mpr fun _ hx hy => hx (hWV hy))
  refine ⟨fun x => b x * f x,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro x
    by_cases h : x ∈ closure V
    · exact hb.contDiffAt.mul (hVU h)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    have hy' : y ∈ Vᶜ := fun h => hy (subset_closure h)
    simp [(hz _).mp hy']
  · apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    by_contra h
    exact hx (by simp [(hz x).mp h])
  intro x hx
  filter_upwards [hW.mem_nhds (hKW hx)] with y hy
  simp [(he _).mp (subset_closure hy)]

end Stability.Period.Routing
