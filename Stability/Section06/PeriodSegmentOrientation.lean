import Stability.Section06.PeriodSegmentTiming
import Stability.Section06.PeriodSegmentAxes
import Stability.Section06.PeriodSegmentPrefix
import Stability.Section06.PeriodSegmentJacobian
import Stability.Section06.PeriodChartVertex

/-! # The sign of the transverse rows on the entire closed port

The transfer prefix is the same along each transverse line. Pauses
and joins are covered by the same calculation. -/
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

open scoped ContDiff

def Agreement (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y)
    (r : U → Z) (X Y : U → ℝ) : Prop :=
  ∀ j, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j)),
    ∀ᶠ u in 𝓝 z, r (v.embed j u) = (early s (loops m ((wireGraph p f).action j)) u).1 ∧
      (X (v.embed j u),Y (v.embed j u)) = (early s (loops m ((wireGraph p f).action j)) u).2 u.2

theorem response_axes (a : Actions) (u : E) : respond a u = a.code (u 1) (u 0) := rfl

theorem frame_of_prefix {ι : Box → U} {z : Box}
    (hd : DifferentiableAt ℝ ι z) (hi : (fderiv ℝ ι z).IsInvertible)
    (hp : 0 < Matrix.det ![fderiv ℝ ι z (1,0), fderiv ℝ ι z (0,![1,0]),
      fderiv ℝ ι z (0,![0,1])]) (w : List Loop)
    (he : ∀ᶠ u in 𝓝 z, r (ι u) = (early s w u).1 ∧
      (X (ι u),Y (ι u)) = (early s w u).2 u.2) :
    Frame s.actions r X Y (ι z) (Tube.longitudinal ι z) := by
  obtain ⟨L,hr,hl⟩ := word_prefix s w (16*z.1)
  apply Prefix.frame (L₀ := L) _ hr hd hi hp
  unfold Prefix
  filter_upwards [he] with u hu
  intro ht
  rw [hu.1,hu.2,he.self_of_nhds.1,early,early,ht,← response_axes]
  exact ⟨rfl,hl _⟩

theorem Agreement.frame (h : v.Agreement s r X Y)
    (j : WireEdge p) (z : Box)
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ closure (port (rho^m) η ((wireGraph p f).action j))) :
    Frame s.actions r X Y (v.embed j z) (Tube.longitudinal (v.embed j) z) :=
  frame_of_prefix ((v.smooth j z hz.2).differentiableAt (by simp)) (v.regular j z hz.2)
    (v.positive j z hz.2) _ (h j z hz)

/-- A physical box reads the right stack along axis zero. -/
def Flat (a : Actions) (r : U → Z) (X Y : U → ℝ) (q : U) :=
  ∃ o : E, ∀ᶠ u in 𝓝 q, r u = r q ∧
    (X u,Y u) = respond a ![u 0 - o 0, u 1 - o 1]

theorem Flat.frame {a : Actions} {q : U} (h : Flat a r X Y q) :
    Frame a r X Y q vertical := by
  obtain ⟨o,ho⟩ := h
  apply straight_frame (l := q 1 - o 1) (r := q 0 - o 0) zero_lt_one zero_lt_one
  filter_upwards [ho] with u hu
  refine ⟨hu.1,?_⟩
  rw [hu.2,response_axes]
  simp

/-- All the covectors that require a positive longitudinal derivative.
The set B contains the straight working regions and the success disk. -/
def directions (v : WireEmbedding p f R η) (B : Set U) : Set (U × Form) :=
  (fun q => (q,vertical)) '' B ∪
    ⋃ j, (fun z => (v.embed j z,Tube.longitudinal (v.embed j) z)) ''
      (Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)))

variable {B : Set U}

theorem compact_directions (v : WireEmbedding p f R η) (hb : IsCompact B) :
    IsCompact (v.directions B) := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  refine (hb.image (continuous_id.prodMk continuous_const)).union (isCompact_iUnion fun j => ?_)
  have hw : IsCompact (closure (port R η ((wireGraph p f).action j))) :=
    (isCompact_closedBall (0:E) (η/2)).of_isClosed_subset isClosed_closure
      (fun _ hz => mem_closedBall_zero_iff.mpr (closed_port_bound hz))
  exact Tube.compact_frames (isCompact_Icc.prod hw)
    (fun z hz => (v.smooth j z hz.2).of_le (by simp)) (fun z hz => v.regular j z hz.2)

theorem Agreement.frames (h : v.Agreement s r X Y)
    (hb : ∀ u ∈ B, Flat s.actions r X Y u) :
    ∀ t ∈ v.directions B, Frame s.actions r X Y t.1 t.2 := by
  rintro t (⟨u,hu,rfl⟩|ht)
  · exact (hb u hu).frame
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp ht
  exact h.frame j z hz

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
