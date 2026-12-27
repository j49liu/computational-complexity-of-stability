import Stability.Section06.PeriodSegmentConnections

/-! Tapering a closed port about its focus preserves the port.
This separates distinct outgoing edges even at independently chosen
scales. Reversing the affine transfer gives the incoming version. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)

variable {b : ℕ} {R η α β M : ℝ} {e : Move b} {x y : E}

theorem closed_port_bound (hx : x ∈ closure (port R η e)) : ‖x‖ ≤ η/2 :=
  show x ∈ {z : E | ‖z‖ ≤ η/2} from
    closure_minimal (fun _ hz => hz.1.le) (isClosed_le continuous_norm continuous_const) hx

namespace Width

variable (h : Width b R η)
include h

theorem scaled_mem (hx : x ∈ closure (port R η e)) (ha : α ∈ Icc (0:ℝ) 1) :
    scaled α (focus R e) x ∈ closure (port R η e) := by
  have he : scaled α (focus R e) x = (1-α) • focus R e + α • x := by
    rw [scaled,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  exact convex_port.closure (subset_closure (h.focus_mem e)) hx
    (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 α)

theorem arrival_mem (hx : x ∈ closure (port R η e)) :
    act R e x ∈ closure (port R η (reverse e)) := by
  rw [← arrival h.large e]
  exact mem_closure_image act_continuous.continuousAt hx

theorem scaled_arrival_mem (hx : x ∈ closure (port R η e)) (ha : α ∈ Icc (0:ℝ) 1) :
    scaled α (focus R (reverse e)) (act R e x) ∈ closure (port R η (reverse e)) :=
  h.scaled_mem (h.arrival_mem hx) ha

variable {I A : Type} {p : Wire.Block I A}
    (l : p.Q ↪ ℕ) (f : Transfer.Letter I A ≃ Letter b) {j k : WireEdge p}

theorem closed_center_inj {i j : p.Q} {e e' : Move b}
    (hx : x ∈ closure (port R η e)) (hy : y ∈ closure (port R η e'))
    (he : siteCenter l i x = siteCenter l j y) : i = j ∧ x = y := by
  obtain ⟨u,hu,hu'⟩ := exists_between h.thin
  apply siteCenter_inj hu' _ _ he
  · linarith [closed_port_bound hx]
  · linarith [closed_port_bound hy]

theorem exit_ne (hne : j ≠ k)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j)))
    (hy : y ∈ closure (port R η ((wireGraph p f).action k)))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) :
    siteCenter l j.src (scaled α (focus R ((wireGraph p f).action j)) x) ≠
      siteCenter l k.src (scaled β (focus R ((wireGraph p f).action k)) y) := by
  intro he
  have h₁ := h.scaled_mem hx ha
  have h₂ := h.scaled_mem hy hb
  obtain ⟨hs,hxy⟩ := h.closed_center_inj l h₁ h₂ he
  exact disjoint_left.mp (wire_exits f h.thin hs hne) h₁ (hxy.symm ▸ h₂)

theorem entry_ne (hne : j ≠ k)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j)))
    (hy : y ∈ closure (port R η ((wireGraph p f).action k)))
    (ha : α ∈ Icc (0:ℝ) 1) (hb : β ∈ Icc (0:ℝ) 1) :
    siteCenter l j.dst (scaled α (focus R (reverse ((wireGraph p f).action j)))
      (act R ((wireGraph p f).action j) x)) ≠
    siteCenter l k.dst (scaled β (focus R (reverse ((wireGraph p f).action k)))
      (act R ((wireGraph p f).action k) y)) := by
  intro he
  have h₁ := h.scaled_arrival_mem hx ha
  have h₂ := h.scaled_arrival_mem hy hb
  obtain ⟨hs,hxy⟩ := h.closed_center_inj l h₁ h₂ he
  have hd := wire_entrances f h.thin h.large hs hne
  rw [arrival h.large,arrival h.large] at hd
  exact disjoint_left.mp hd h₁ (hxy.symm ▸ h₂)

theorem closed_center_le (hl : ∀ i, (l i:ℝ)+1 ≤ M) (i : p.Q)
    (hx : x ∈ closure (port R η e)) : siteCenter l i x 0 ≤ M := by
  have hb : |x 0| ≤ η/2 := (norm_le_pi_norm x 0).trans (closed_port_bound hx)
  change (l i:ℝ) + x 0 ≤ M
  linarith [le_abs_self (x 0),h.thin,hl i]

theorem exit_le (hl : ∀ i, (l i:ℝ)+1 ≤ M)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j))) (ha : α ∈ Icc (0:ℝ) 1) :
    siteCenter l j.src (scaled α (focus R ((wireGraph p f).action j)) x) 0 ≤ M :=
  h.closed_center_le l hl _ (h.scaled_mem hx ha)

theorem entry_le (hl : ∀ i, (l i:ℝ)+1 ≤ M)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j))) (ha : α ∈ Icc (0:ℝ) 1) :
    siteCenter l j.dst (scaled α (focus R (reverse ((wireGraph p f).action j)))
      (act R ((wireGraph p f).action j) x)) 0 ≤ M :=
  h.closed_center_le l hl _ (h.scaled_arrival_mem hx ha)

theorem exit_bound (hl : ∀ i, l i < Fintype.card p.Q)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j))) (ha : α ∈ Icc (0:ℝ) 1) :
    siteCenter l j.src (scaled α (focus R ((wireGraph p f).action j)) x) 0 ≤
      (Fintype.card p.Q:ℝ)+1 :=
  h.exit_le l f (fun i => by gcongr; exact (hl i).le) hx ha

theorem entry_bound (hl : ∀ i, l i < Fintype.card p.Q)
    (hx : x ∈ closure (port R η ((wireGraph p f).action j))) (ha : α ∈ Icc (0:ℝ) 1) :
    siteCenter l j.dst (scaled α (focus R (reverse ((wireGraph p f).action j)))
      (act R ((wireGraph p f).action j) x)) 0 ≤ (Fintype.card p.Q:ℝ)+1 :=
  h.entry_le l f (fun i => by gcongr; exact (hl i).le) hx ha

end Width
end Stability.Period.Routing.Chart.Segment
