import Stability.Section06.PeriodSegmentWork

/-! # Only the incident collars meet a vertex room -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment.WireEmbedding
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)

variable {b : ℕ} {R η : ℝ} {I A : Type} {p : Wire.Block I A}
  {f : Transfer.Letter I A ≃ Letter b}

def Isolated (v : WireEmbedding p f R η) : Prop :=
  ∀ i, ∀ z ∈ room η, ∀ j, ∀ w ∈ Icc (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)),
    v.atSite i z = v.embed j w →
      (i = j.src ∧ w.1 ≤ 1/112) ∨ (i = j.dst ∧ 1-1/112 ≤ w.1)

private theorem room_abs {z : Box} (hz : z ∈ room η) : |z.2 0| ≤ 2*η :=
  (norm_le_pi_norm z.2 0).trans (mem_closedBall_zero_iff.mp hz.2)

theorem site_unique (v : WireEmbedding p f R η) (_h : Width b R η) (ht : η < 1/4)
    {i k : p.Q} {z w : Box} (hz : z ∈ room η) (hw : w ∈ room η)
    (he : v.atSite i z = v.atSite k w) : i = k := by
  have he₀ : (v.label i:ℝ) + z.2 0 = (v.label k:ℝ) + w.2 0 := congrFun he 0
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp (room_abs hz)
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp (room_abs hw)
  have h₁ : v.label i < v.label k + 1 := by
    exact_mod_cast (show (v.label i:ℝ) < v.label k + 1 by linarith [ht])
  have h₂ : v.label k < v.label i + 1 := by
    exact_mod_cast (show (v.label k:ℝ) < v.label i + 1 by linarith [ht])
  exact v.label.injective (by omega)

open Connections in
private theorem room_time {l : p.Q ↪ ℕ} {M : ℝ} (c : Connections l R η M f)
    (h : Width b R η) (hl : ∀ i, (l i:ℝ) + 1 ≤ M) (hc : c.clear)
    {i : p.Q} {z w : Box} {j : WireEdge p} (hz : z ∈ room η)
    (hw : w.2 ∈ closure (port R η ((wireGraph p f).action j)))
    (he : (c.full h hl hc).atSite i z = (c.full h hl hc).embed j w) :
    w.1 ≤ 1/112 ∨ 1-1/112 ≤ w.1 := by
  have ht : z.1 = c.joined j (clock w) 2 := congrFun he 2
  rcases le_or_gt (clock w).1 0 with h₀|h₀
  · rw [c.first j h₀] at ht
    change z.1 = 1 + (clock w).1 * 12 at ht
    rw [clock_eq] at ht
    left
    linarith [hz.1.2]
  rcases le_or_gt 1 (clock w).1 with h₁|h₁
  · rw [c.last j h₁] at ht
    change z.1 = -1 + ((clock w).1 - 1)*12 at ht
    rw [clock_eq] at ht
    right
    linarith [hz.1.1]
  have hx : (l i:ℝ) + z.2 0 = c.joined j (clock w) 0 := congrFun he 0
  rw [c.middle j ⟨h₀,h₁⟩] at hx ht
  exfalso
  rcases hc j (clock w) ⟨⟨h₀,h₁⟩,by rwa [clock_eq]⟩ with ho|ho
  · linarith [hl i,h.thin,(abs_le.mp (room_abs hz)).2]
  · rw [← ht] at ho
    exact ho.not_ge (abs_le.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩)


/-- Every site meets only its incident passages, and only on the straight
parts where their affine formulas are valid. -/
theorem isolated_embedding (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (h : Width b R η) (ht : η < 1/4) : ∃ v : WireEmbedding p f R η, v.Isolated := by
  let l : p.Q ↪ ℕ := (Fintype.equivFin p.Q).toEmbedding.trans Fin.valEmbedding
  obtain ⟨M,hM⟩ := (finite_range fun i => (l i:ℝ) + 1).bddAbove
  have hl (i : p.Q) : (l i:ℝ) + 1 ≤ M := hM (mem_range_self i)
  obtain ⟨c,hc⟩ := wire_tubes_clear l f h M
  let v := c.full h hl hc
  refine ⟨v,?_⟩
  intro i z hz j w hw he
  have hb (x : E) (hx : ‖x‖ ≤ η/2) : x ∈ closedBall (0:E) (2*η) :=
    mem_closedBall_zero_iff.mpr (by linarith [h.positive])
  rcases room_time c h hl hc hz hw.2 he with hw₀|hw₁
  · left
    refine ⟨?_,hw₀⟩
    have he' : v.atSite i z = v.atSite j.src (14*w.1,w.2) :=
      he.trans (v.start j w.1 (by linarith) w.2)
    have hh : z.1 = 14*w.1 := congrFun he' 2
    exact v.site_unique h ht (w := (14*w.1,w.2)) hz
      ⟨hh ▸ hz.1,hb _ (closed_port_bound hw.2)⟩ he'
  · right
    refine ⟨?_,hw₁⟩
    have he' : v.atSite i z = v.atSite j.dst
        (14*(w.1-1),act R ((wireGraph p f).action j) w.2) :=
      he.trans (v.finish j w.1 (by linarith) w.2)
    have hh : z.1 = 14*(w.1-1) := congrFun he' 2
    exact v.site_unique h ht hz ⟨hh ▸ hz.1,hb _ (closed_port_bound (h.arrival_mem hw.2))⟩ he'

end Stability.Period.Routing.Chart.Segment.WireEmbedding

