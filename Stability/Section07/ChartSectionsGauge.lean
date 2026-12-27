import Stability.Section07.ChartSectionsReplay
import Stability.Section07.ChartLayout

/-! The readout uses only the two recovered codes at the selected
section. Both codes are relative to the same smooth reference map. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Section (E)
open FrameData Filter Topology
open Period.Routing (read Close)
open Period.Routing.Chart (tracked_network)


variable {K : ℝ} {F : Constants K} {d : FrameData} {η : ℝ}

def sample (f : d.Field) (W : d.Windows) (F : Constants K) (η : ℝ) (u : U) (j : ℕ) :=
  u ∈ W.A ∪ W.B ∧ Period.Routing.Chart.Segment.Signal (Parameter.base ^ F.m) η
    (f.codes d.p d.action u) j

theorem gauge {J : Type} [Finite J] (t : J → Tube d)
    (hp : ∀ x ∈ d.W, ContDiffAt ℝ 2 d.p x) {ε : ℝ} (he : 0 < ε)
    (hη : η < F.δ/1000) :
    ∃ (f : d.Field) (q : ℚ), f.Tracks d.p ∧
      Close d.W ε d.p f.F ∧ Close d.W ε d.X (read f.X) ∧ Close d.W ε d.Y (read f.Y) ∧
      (∀ j, (t j).Controlled f) ∧
      ∀ W : d.Windows, ∃ R : Reading (W.chart f q) F, R.seen = sample f W F η := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
  obtain ⟨δ,hd,h₀,h₁⟩ := ((FrameData.uniform t).and (hpos.and hlt)).exists
  obtain ⟨f,q,ht,hF,hX,hY,hm⟩ := tracked_network d.paths d.compact d.covered hp d.strip
    d.smoothX d.smoothY d.directions d.work d.frames d.member d.disk F.positive F.small hη h₀
  refine ⟨f,q,ht,fun x hx => (hF x hx).trans h₁,fun x hx => (hX x hx).trans h₁,
    fun x hx => (hY x hx).trans h₁,fun j => hd j f hF hX hY,fun W => ⟨⟨sample f W F η,?_⟩,rfl⟩⟩
  rintro y j ⟨hy,l,u,v,rfl,hu,hv,hl,hr⟩
  obtain ⟨hK,hz⟩ := W.vertices hy
  have hb : d.p y .base = 1 := by rw [hz,d.base]
  exact hm y hK (W.plane _ hy) hb _ u v l
    (show 0 < Parameter.base ^ F.m by linarith [F.large]) hu hv hl hr


end Stability.Radial.Lift.Chart
