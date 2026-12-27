import Stability.Section06.PeriodSegmentUnit
import Stability.Section06.PeriodSegmentTube

/-! # The smooth embedding of the wire graph

No geometric hypotheses are imposed on the finite circuit. The tube
coordinates are nonsingular on each closed port. Injectivity and
separation apply to the open passages. The endpoints may be incident
to the same vertex, even on one edge. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open scoped ContDiff
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {l : p.Q ↪ ℕ} {M : ℝ}

structure WireEmbedding (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (R η : ℝ) where
  label : p.Q ↪ ℕ
  embed : WireEdge p → Box → U
  smooth : ∀ j (z : Box), z.2 ∈ closure (port R η ((wireGraph p f).action j)) →
    ContDiffAt ℝ ∞ (embed j) z
  regular : ∀ j (z : Box), z.2 ∈ closure (port R η ((wireGraph p f).action j)) →
    (fderiv ℝ (embed j) z).IsInvertible
  unique : ∀ i j, ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action i)),
    ∀ u ∈ Ioo (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)),
    embed i z = embed j u → i = j ∧ z = u
  clear : ∀ i j, ∀ z ∈ Ioo (0:ℝ) 1 ×ˢ closure (port R η ((wireGraph p f).action j)),
    ∀ x ∈ square η, horizontal (siteCenter label i x) 0 ≠ embed j z
  height : ∀ j t, t ≤ 1/14 → ∀ x, embed j (t,x) 2 = 14*t
  start : ∀ j t, t ≤ 1/56 → ∀ x, embed j (t,x) = horizontal (siteCenter label j.src x) (14*t)
  finish : ∀ j t, 55/56 ≤ t → ∀ x, embed j (t,x) =
    horizontal (siteCenter label j.dst (act R ((wireGraph p f).action j) x)) (14*(t-1))

namespace Connections
variable (c : Connections l R η M f)

def full (h : Width b R η) (hl : ∀ i, (l i:ℝ) + 1 ≤ M) (hc : c.clear) :
    WireEmbedding p f R η where
  label := l
  embed := c.passage
  smooth j _ hz := (c.passage_regular h.large j hz).1
  regular j _ hz := (c.passage_regular h.large j hz).2
  height j t ht x := by
    rw [passage,Function.comp_apply,clock_eq,c.first j (by dsimp; linarith),c.go_eq]
    change 1 + (14*t/12-1/12)*12 = _
    ring
  start j _ := c.departure j
  finish j _ := c.arrival j
  unique i j z hz u hu he := by
    obtain ⟨hij,hzu⟩ := c.unique h hl hc (clock_maps hz) (clock_maps hu) he
    exact ⟨hij,stretchTime.injective (sub_left_inj.mp hzu)⟩
  clear i j z hz x hx he := by
    have hs := (c.location h hl hc (clock_maps hz)).2.2
    change horizontal (siteCenter l i x) 0 = c.joined j (clock z) at he
    rw [← he] at hs
    have hm : M < (l i:ℝ) + x 0 := hs rfl
    have hb : |x 0| < 3*η/4 := (norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx)
    linarith [hl i,h.thin,le_abs_self (x 0)]

end Connections

theorem wire_embedding (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (h : Width b R η) : Nonempty (WireEmbedding p f R η) := by
  let l : p.Q ↪ ℕ := (Fintype.equivFin p.Q).toEmbedding.trans Fin.valEmbedding
  obtain ⟨M,hM⟩ := (finite_range fun i => (l i:ℝ) + 1).bddAbove
  obtain ⟨c,hc⟩ := wire_tubes_clear l f h M
  exact ⟨c.full h (fun i => hM (mem_range_self i)) hc⟩

end Stability.Period.Routing.Chart.Segment
