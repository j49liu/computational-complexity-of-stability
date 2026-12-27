import Stability.Section06.PeriodSegmentWork
import Stability.Section06.PeriodSegmentCoincidence

/-! # Local reference maps at the straight sites and the passages

Using neighborhoods at all points of the closed sets keeps the
transverse derivatives fixed up to every boundary. -/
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

structure Installed (v : WireEmbedding p f (rho^m) η) (s : Pull.System x y)
    (r : U → Z) (X Y : U → ℝ) : Prop where
  sites : ∀ i, ∀ z ∈ room η, ∀ᶠ q in 𝓝 (v.atSite i z),
    (r q,X q,Y q) = siteValue v.label s i q
  tubes : v.Agreement s r X Y

namespace Installed
variable (h : v.Installed s r X Y)
include h

theorem reference : v.Reference s v.rooms r X Y where
  compact := v.compact_rooms
  agreement := h.tubes
  flat q hq := by
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hq
    have hr : r (v.atSite i z) = basepoint x y :=
      congrArg Prod.fst (h.sites i z hz).self_of_nhds
    refine ⟨hr,![(v.label i:ℝ),0],?_⟩
    filter_upwards [h.sites i z hz] with u hu
    rw [hr]
    obtain ⟨ha,hb⟩ := Prod.mk.inj hu
    exact ⟨ha,by simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,sub_zero] using hb⟩

theorem site (i : p.Q) (z : Box) (hz : z ∈ room η) :
    (r (v.atSite i z),X (v.atSite i z),Y (v.atSite i z)) =
      (basepoint x y,respond s.actions z.2) :=
  (h.sites i z hz).self_of_nhds.trans (siteValue_horizontal v.label s i z.2 z.1)

theorem full (hw : Width b (rho^m) η) (j : WireEdge p) (z : Box)
    (hz : z ∈ schedule ×ˢ port (rho^m) η ((wireGraph p f).action j)) :
    (r (v.embed j z),X (v.embed j z),Y (v.embed j z)) =
      transfer s m ((wireGraph p f).action j) z := by
  have hb (u : E) (hu : ‖u‖ ≤ η/2) : u ∈ closedBall (0:E) (2*η) :=
    mem_closedBall_zero_iff.mpr (by linarith [hw.positive])
  have hl : -((1:ℝ)/112) < z.1 := hz.1.1
  have hu : z.1 < 1+1/112 := hz.1.2
  rcases le_or_gt z.1 0 with h₁|h₁
  · apply Eq.trans _ (v.start_germ s (z := z) (by linarith) j).self_of_nhds
    have he := v.start j z.1 (by linarith) z.2
    rw [Prod.mk.eta] at he
    rw [he]
    exact (h.sites j.src (14*z.1,z.2)
      ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hb _ hz.2.1.le⟩).self_of_nhds
  rcases le_or_gt 1 z.1 with h₂|h₂
  · apply Eq.trans _ (v.finish_germ s (z := z) (by linarith) j).self_of_nhds
    have he := v.finish j z.1 (by linarith) z.2
    rw [Prod.mk.eta] at he
    rw [he]
    exact (h.sites j.dst (14*(z.1-1),act (rho^m) ((wireGraph p f).action j) z.2)
      ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,hb _ hz.2.2.le⟩).self_of_nhds
  exact Prod.ext_iff.mpr (h.tubes j z ⟨⟨h₁.le,h₂.le⟩,subset_closure hz.2⟩).self_of_nhds

end Installed

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
