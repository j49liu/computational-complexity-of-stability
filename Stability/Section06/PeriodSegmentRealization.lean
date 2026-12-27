import Stability.Section06.PeriodSegmentInstalled
import Stability.Section06.PeriodSegmentSiteClear
import Stability.Section06.PeriodSegmentLocalFormula
import Stability.Section06.PeriodSegmentFiniteGluing

/-! # A single ambient reference for the whole wire graph

At a vertex, the formula is affine in the two physical stack coordinates.
In each tube, a local inverse reads the state of the loop and the two
transported coordinates. The formulas agree near all common images. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

variable {j k : WireEdge p} {i : p.Q} {z w : Box}

theorem Isolated.agree (hi : v.Isolated) (s : Pull.System x y)
    (hz : z ∈ room η)
    (hw : w ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
    (he : v.atSite i z = v.embed j w) :
    siteValue v.label s i =ᶠ[𝓝 (v.embed j w)] v.formula s j w := by
  refine v.transfer_unique s hw.2 ?_ (v.formula_embed s j w hw.2)
  rcases hi i z hz j w hw he with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · exact v.start_germ s ht j
  · exact v.finish_germ s ht j

theorem Isolated.install (hi : v.Isolated) (hw : Width b (rho^m) η) (ht : η < 1/4)
    (s : Pull.System x y) : ∃ r X Y, v.Installed s r X Y := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  let K : p.Q ⊕ WireEdge p → Set Box :=
    Sum.elim (fun _ => room η)
      (fun j => Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)))
  let e := Sum.elim v.atSite v.embed
  let F := Sum.elim (fun i (_ : Box) => siteValue v.label s i) (v.formula s)
  have hc : ∀ j, IsCompact (K j) := by
    rintro (i|j)
    · exact isCompact_Icc.prod (isCompact_closedBall _ _)
    · exact isCompact_Icc.prod ((isCompact_closedBall (0:E) (η/2)).of_isClosed_subset
        isClosed_closure (fun _ hz => mem_closedBall_zero_iff.mpr (closed_port_bound hz)))
  have he : ∀ j, ContinuousOn (e j) (K j) := by
    rintro (i|j)
    · exact (v.atSite_smooth i).continuous.continuousOn
    · exact fun z hz => (v.smooth j z hz.2).continuousAt.continuousWithinAt
  have hl : ∀ j, ∀ z ∈ K j, ∀ᶠ w in 𝓝 z, w ∈ K j → F j z =ᶠ[𝓝 (e j w)] F j w := by
    rintro (i|j) z hz
    · exact Eventually.of_forall fun _ _ => EventuallyEq.rfl
    · exact (v.formula_local s j z hz.2).mono fun _ hu hw' => hu hw'.2
  have hf : ∀ j, ∀ z ∈ K j, ∀ k, ∀ w ∈ K k,
      e j z = e k w → F j z =ᶠ[𝓝 (e k w)] F k w := by
    rintro (i|j) z hz (a|k) w hu he'
    · have : i = a := v.site_unique hw ht hz hu he'
      subst a
      exact EventuallyEq.rfl
    · exact hi.agree s hz hu he'
    · rw [← he']
      exact (hi.agree s hu hz he'.symm).symm
    · rw [← he']
      exact v.coincidence_ambient hw s hz hu he' (v.formula_embed s _ _ hz.2)
        (v.formula_embed s _ _ hu.2)
  obtain ⟨g,hg⟩ := glue_finite K e F hc he hl hf
  refine ⟨fun q => (g q).1,fun q => (g q).2.1,fun q => (g q).2.2,
    fun i z hz => hg (.inl i) z hz,?_⟩
  intro j z hz
  have ha : g =ᶠ[𝓝 (v.embed j z)] v.formula s j z := hg (.inr j) z hz
  filter_upwards [(v.smooth j z hz.2).continuousAt.eventually ha,
    v.formula_embed s j z hz.2] with u hu hu'
  exact Prod.mk.inj (show ((g (v.embed j u)).1,(g (v.embed j u)).2.1,(g (v.embed j u)).2.2) =
    _ from hu.trans hu')

theorem install (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (hw : Width b (rho^m) η) (ht : η < 1/4) (s : Pull.System x y) :
    ∃ v : WireEmbedding p f (rho^m) η, v.Isolated ∧ ∃ r X Y, v.Installed s r X Y := by
  obtain ⟨v,hv⟩ := isolated_embedding p f hw ht
  exact ⟨v,hv,hv.install hw ht s⟩

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
