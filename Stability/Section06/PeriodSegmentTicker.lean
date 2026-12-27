import Stability.Section06.PeriodSegmentBands

/-! # The word time on each outgoing arm -/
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

def ticker (u : U) := 16 * u 2 / 14
def band := ticker ⁻¹' Icc (1/4:ℝ) (3/4)
def script (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b) (m : ℕ)
    (j : WireEdge p) := loops m ((wireGraph p f).action j)

theorem ticker_cont : Continuous ticker := by unfold ticker; fun_prop

theorem ticker_eq (v : WireEmbedding p f R η) (j : WireEdge p) {z : Box} (ht : z.1 ≤ 1/14) :
    ticker (v.embed j z) = 16*z.1 := by
  have he := v.height j z.1 ht z.2
  rw [Prod.mk.eta] at he
  unfold ticker
  rw [he]
  ring

theorem Agreement.runs (h : v.Agreement s r X Y) (j : WireEdge p) :
    v.run j ⊆ interior {q | r q = (word s (script p f m j) (ticker q)).1} := by
  rintro _ ⟨z,hz,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  change ∀ᶠ q in 𝓝 (v.embed j z), r q = (word s (script p f m j) (ticker q)).1
  rw [← v.map_nhds_embed j z hz.2,eventually_map]
  have ht : z.1 < 1/14 := by linarith [hz.1.2]
  filter_upwards [h j z ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩,
    continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with u hu hu'
  rw [v.ticker_eq j hu'.le]
  exact hu.1

theorem Installed.pause (h : v.Installed s r X Y) {q : U} (hq : q ∈ v.work v.rooms)
    (hn : ∀ j, q ∉ v.run j) :
    q ∈ interior {u | r u = basepoint x y} ∧ (q ∉ band ∨ q ∈ v.rest) := by
  obtain ⟨t,hu,rfl⟩ := hq
  rcases hu with ⟨u,hu,rfl⟩|hu
  · obtain ⟨ha,_,hb⟩ := h.reference.flat u hu
    exact ⟨mem_interior_iff_mem_nhds.mpr (hb.mono fun _ hw => hw.1.trans ha),.inr (.inl hu)⟩
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  have ht : z.1 < 1/64 ∨ 3/64 < z.1 := by
    by_contra! h'
    exact hn j ⟨z,⟨h',hz.2⟩,rfl⟩
  constructor
  · apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ u in 𝓝 (v.embed j z), r u = basepoint x y
    rw [← v.map_nhds_embed j z hz.2,eventually_map]
    rcases ht with ht|ht
    · filter_upwards [h.tubes j z hz,continuous_fst.continuousAt.eventually
        (gt_mem_nhds ht)] with u hu ha
      rw [hu.1,early,word_start s _ (by linarith : 16*u.1 ≤ 1/4)]
      rfl
    filter_upwards [h.tubes j z hz,continuous_fst.continuousAt.eventually
      (lt_mem_nhds ht)] with u hu ha
    rw [hu.1,early,word_finish s _ (by linarith : 3/4 ≤ 16*u.1)]
    rfl
  rcases le_or_gt z.1 (1/14) with he|he
  · left
    change ticker (v.embed j z) ∉ Icc _ _
    rw [v.ticker_eq j he]
    rcases ht with ht|ht <;> simp only [mem_Icc] <;> intro hh <;> linarith
  right
  exact Or.inr (mem_iUnion.mpr ⟨j,z,⟨.inr ⟨by linarith,hz.1.2⟩,hz.2⟩,rfl⟩)

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
