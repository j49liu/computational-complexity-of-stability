import Stability.Section06.PeriodSegmentSetup

/-! # Separating the running parts of the wire graph -/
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

def pieces (v : WireEmbedding p f R η) (j : WireEdge p) (L : Set ℝ) :=
  v.embed j '' (L ×ˢ closure (port R η ((wireGraph p f).action j)))

theorem compact_pieces (v : WireEmbedding p f R η) (j : WireEdge p) {L : Set ℝ}
    (h : IsCompact L) : IsCompact (v.pieces j L) := by
  have hc : IsCompact (closure (port R η ((wireGraph p f).action j))) :=
    (isCompact_closedBall (0:E) (η/2)).of_isClosed_subset isClosed_closure
      (fun _ hz => mem_closedBall_zero_iff.mpr (closed_port_bound hz))
  exact (h.prod hc).image_of_continuousOn fun z hz =>
    (v.smooth j z hz.2).continuousAt.continuousWithinAt

def run (v : WireEmbedding p f R η) (j : WireEdge p) :=
  v.pieces j (Icc (1/64:ℝ) (3/64))

def rest (v : WireEmbedding p f R η) :=
  v.rooms ∪ ⋃ j, v.pieces j (Icc (0:ℝ) (1/80) ∪ Icc (1/16) 1)

theorem closed_rest (v : WireEmbedding p f R η) : IsClosed v.rest := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  exact (v.compact_rooms.union (isCompact_iUnion fun j =>
    v.compact_pieces j (isCompact_Icc.union isCompact_Icc))).isClosed

theorem separate_run (v : WireEmbedding p f R η) :
    Pairwise (fun j k => Disjoint (v.run j) (v.run k)) := by
  intro j k hn
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨u,hu,he⟩
  exact hn (v.unique j k z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩
    u ⟨⟨by linarith [hu.1.1],by linarith [hu.1.2]⟩,hu.2⟩ he.symm).1

theorem Isolated.excludes {v : WireEmbedding p f R η} (hi : v.Isolated)
    (hw : Width b R η) (j : WireEdge p) : Disjoint (v.run j) v.rest := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hu
  have ht : z.1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  rcases hu with h|h
  · obtain ⟨i,w,hz',he⟩ := mem_iUnion.mp h
    rcases hi i w hz' j z ⟨Ioo_subset_Icc_self ht,hz.2⟩ he with h'|h'
    · linarith [h'.2,hz.1.1]
    · linarith [h'.2,hz.1.2]
  obtain ⟨k,⟨t,u⟩,⟨h₀,hp⟩,he⟩ := mem_iUnion.mp h
  have ht' : t ∈ Icc (0:ℝ) 1 := by
    rcases h₀ with ha|ha <;> exact ⟨by linarith [ha.1],by linarith [ha.2]⟩
  rcases ht'.1.eq_or_lt with h₁|h₁
  · subst t
    rw [v.start _ _ (by norm_num),mul_zero] at he
    exact v.clear k.src j z ⟨ht,hz.2⟩ u (mem_ball_zero_iff.mpr
      (by linarith [closed_port_bound hp,hw.positive])) he
  rcases ht'.2.eq_or_lt with h₂|h₂
  · subst t
    rw [v.finish _ _ (by norm_num),sub_self,mul_zero] at he
    exact v.clear k.dst j z ⟨ht,hz.2⟩ _ (mem_ball_zero_iff.mpr
      (by linarith [closed_port_bound (hw.arrival_mem hp),hw.positive])) he
  have he' : (t,u) = z := (v.unique k j (t,u) ⟨⟨h₁,h₂⟩,hp⟩ z ⟨ht,hz.2⟩ he).2
  subst z
  rcases h₀ with ha|ha
  · linarith [ha.2,hz.1.1]
  · linarith [ha.1,hz.1.2]

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
