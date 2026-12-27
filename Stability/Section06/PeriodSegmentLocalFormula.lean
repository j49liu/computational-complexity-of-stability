import Stability.Section06.PeriodSegmentAmbient

/-! # Ambient formulas from local tube coordinates -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Angle Routing.Cross Tube.Motion Filter Topology
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
open scoped ContDiff

variable {b m : ℕ} {x y η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b}
  (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y) (j : WireEdge p) (z : Box)

private theorem strict_equiv
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ∃ L : Box ≃L[ℝ] U, HasStrictFDerivAt (v.embed j) (L : Box →L[ℝ] U) z := by
  obtain ⟨L,hL⟩ := v.regular j z hz
  exact ⟨L,by rw [hL]; exact (v.smooth j z hz).hasStrictFDerivAt (by simp)⟩

theorem map_nhds_embed
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))) :
    map (v.embed j) (𝓝 z) = 𝓝 (v.embed j z) :=
  (v.strict_equiv j z hz).choose_spec.map_nhds_eq_of_equiv

private theorem decoder_exists :
    ∃ d : U → Box, z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j)) →
      ∀ᶠ u in 𝓝 z, d (v.embed j u) = u := by
  by_cases hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))
  · obtain ⟨L,hL⟩ := v.strict_equiv j z hz
    exact ⟨hL.localInverse (v.embed j) L z,fun _ => hL.eventually_left_inverse⟩
  · exact ⟨fun _ => z,fun h => (hz h).elim⟩

/-- Read the loop position and the response in a local inverse chart.
Only the germ at the physical image of a closed port point is used. -/
def formula (q : U) : Z × ℝ × ℝ :=
  let u := (v.decoder_exists j z).choose q
  let a := early s (loops m ((wireGraph p f).action j)) u
  (a.1,a.2 u.2)

theorem formula_embed
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ∀ᶠ u in 𝓝 z, v.formula s j z (v.embed j u) =
      ((early s (loops m ((wireGraph p f).action j)) u).1,
       (early s (loops m ((wireGraph p f).action j)) u).2 u.2) := by
  filter_upwards [(v.decoder_exists j z).choose_spec hz] with u hu
  unfold formula
  rw [hu]

theorem formula_local
    (hz : z.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j))) :
    ∀ᶠ w in 𝓝 z, w.2 ∈ closure (port (rho^m) η ((wireGraph p f).action j)) →
      v.formula s j z =ᶠ[𝓝 (v.embed j w)] v.formula s j w := by
  filter_upwards [(v.formula_embed s j z hz).eventually_nhds] with w h
  intro hw
  rw [← v.map_nhds_embed j w hw,Filter.EventuallyEq,eventually_map]
  filter_upwards [h,v.formula_embed s j w hw] with u hu hu'
  exact hu.trans hu'.symm

end Stability.Period.Routing.Chart.Segment.WireEmbedding

