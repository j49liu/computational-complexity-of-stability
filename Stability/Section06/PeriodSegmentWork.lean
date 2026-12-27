import Stability.Section06.PeriodSegmentAmbient
import Stability.Section06.PeriodSegmentInstall

/-! # The compact region used for approximation

The projection of the covector set consists exactly of the straight
regions and the images of the closed passages. -/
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

variable {B : Set U}

def work (v : WireEmbedding p f R η) (B : Set U) := Prod.fst '' v.directions B

theorem work_straight (v : WireEmbedding p f R η) : B ⊆ v.work B :=
  fun q hq => ⟨(q,vertical),Or.inl ⟨q,hq,rfl⟩,rfl⟩

theorem work_passage (v : WireEmbedding p f R η) (B : Set U) (j : WireEdge p) :
    MapsTo (v.embed j) (Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j))) (v.work B) :=
  fun z hz => ⟨_,Or.inr (mem_iUnion.mpr ⟨j,z,hz,rfl⟩),rfl⟩

structure Reference (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y)
    (B : Set U) (r : U → Z) (X Y : U → ℝ) : Prop where
  compact : IsCompact B
  flat : ∀ u ∈ B, r u = basepoint x y ∧ Flat s.actions r X Y u
  agreement : v.Agreement s r X Y

namespace Reference
variable (h : v.Reference s B r X Y)
include h

theorem smooth : ∀ u ∈ v.work B, ContDiffAt ℝ 1 (fun q => (X q,Y q)) u := by
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with ⟨u,hu,rfl⟩|ht
  · exact (h.flat u hu).2.smooth
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp ht
  exact h.agreement.smooth j z hz

theorem strip : ∀ u ∈ v.work B, u 2 = 0 → ∀ᶠ w in 𝓝 u, r w = basepoint x y := by
  rintro _ ⟨t,ht,rfl⟩ he
  rcases ht with ⟨u,hu,rfl⟩|ht
  · obtain ⟨hu',_,ho⟩ := h.flat u hu
    exact ho.mono fun _ hw => hw.1.trans hu'
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp ht
  exact h.agreement.strip j z hz he

end Reference

def room (η : ℝ) := Icc (-(1:ℝ)/8) (1/8) ×ˢ closedBall (0:E) (2*η)

def atSite (v : WireEmbedding p f R η) (i : p.Q) (z : Box) : U :=
  horizontal (siteCenter v.label i z.2) z.1

theorem atSite_smooth (v : WireEmbedding p f R η) (i : p.Q) :
    ContDiff ℝ 1 (v.atSite i) := by
  unfold atSite horizontal siteCenter
  rw [contDiff_pi]
  intro j
  fin_cases j <;> simp <;> fun_prop

def rooms (v : WireEmbedding p f R η) := ⋃ i, v.atSite i '' room η

theorem compact_rooms (v : WireEmbedding p f R η) : IsCompact v.rooms :=
  isCompact_iUnion fun i => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (v.atSite_smooth i).continuous

theorem extend (v : WireEmbedding p f R η) (h : Width b R η) (hb : v.rooms ⊆ B)
    (j : WireEdge p) : MapsTo (v.embed j)
      (extended R η (1/112) ((wireGraph p f).action j)) (v.work B) := by
  rintro ⟨t,u⟩ ⟨⟨ht,ht'⟩,hu⟩
  change -((1:ℝ)/112) ≤ t at ht
  change t ≤ 1+1/112 at ht'
  have hc (w : E) (hw : ‖w‖ ≤ η/2) : w ∈ closedBall (0:E) (2*η) :=
    mem_closedBall_zero_iff.mpr (by linarith [h.positive])
  rcases le_or_gt t 0 with h₁|h₁
  · rw [v.start j _ (by linarith)]
    exact v.work_straight (hb (mem_iUnion.mpr ⟨j.src,(14*t,u),
      ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hc _ (closed_port_bound hu)⟩,rfl⟩))
  rcases le_or_gt 1 t with h₂|h₂
  · rw [v.finish j _ (by linarith)]
    exact v.work_straight (hb (mem_iUnion.mpr ⟨j.dst,(14*(t-1),act R ((wireGraph p f).action j) u),
      ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hc _ (closed_port_bound (h.arrival_mem hu))⟩,rfl⟩))
  exact v.work_passage B j (x := (t,u)) ⟨⟨h₁.le,h₂.le⟩,hu⟩

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
