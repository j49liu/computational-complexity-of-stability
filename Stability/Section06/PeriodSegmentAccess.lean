import Stability.Section06.PeriodSegmentInstalled

/-! # Canonical slices and the drawing before approximation -/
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

structure Access (v : WireEmbedding p f R η) (d : Success) (N : Set U) : Prop where
  site : ∀ i, ∀ u ∈ square η, v.atSite i (0,u) ∈ N
  core : ∀ j, MapsTo (v.embed j) (Icc (0:ℝ) 1 ×ˢ core R η ((wireGraph p f).action j)) N
  avoids : ∀ j, ∀ z ∈ Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)),
    d.Q (v.embed j z) ≠ 0

def span := Ioo (-(1:ℝ)/8) (1/8)

theorem span_subset (h : 0 < η) : span ×ˢ square η ⊆ room η := by
  rintro z ⟨ht,hu⟩
  refine ⟨Ioo_subset_Icc_self ht,mem_closedBall_zero_iff.mpr ?_⟩
  linarith [mem_ball_zero_iff.mp hu]

namespace Access
variable (a : v.Access d N) (hw : Width b (rho^m) η)

def slice (i : p.Q) : Slice (v.work v.rooms) N η where
  embed := v.atSite i
  time := span
  region := room η
  start := by norm_num [span]
  opened := isOpen_Ioo
  compact := isCompact_Icc.prod (isCompact_closedBall _ _)
  range := span_subset hw.positive
  image z hz := v.work_straight (mem_iUnion.mpr ⟨i,z,hz,rfl⟩)
  smooth _ _ := (v.atSite_smooth i).contDiffAt
  inside := a.site i

def data (h : v.Installed s r X Y) :
    v.Data s d (v.work v.rooms) N (v.directions v.rooms) r where
  slice := a.slice hw
  face _ _ := rfl
  range := v.extend hw Subset.rfl
  inside := a.core
  frame j z hz := Or.inr (mem_iUnion.mpr ⟨j,z,hz,rfl⟩)
  avoids := a.avoids
  reference j z hz := congrArg Prod.fst (h.full hw j z hz)

theorem prescribed (h : v.Installed s r X Y) : (a.data hw h).drawing.Prescribed X Y := by
  apply Data.prescribed
  · intro i z hz
    exact congrArg Prod.snd (h.site i z (span_subset hw.positive hz))
  · intro j z hz
    exact congrArg Prod.snd (h.full hw j z hz)

end Access

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
