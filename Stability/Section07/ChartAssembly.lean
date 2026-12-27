import Stability.Section07.ChartSectionsGauge

/-! The remaining construction uses the finite graph of Lemma 4.2.
A single family of local sections suffices for soundness and replay. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Section (E)
open FrameData Filter Topology
open Period.Routing (read Close)
open Period.Routing.Chart (tracked_network)


variable {K : ℝ} {s : WindowCode.System} {b : ℕ}

def Assembled (s : WindowCode.System) (f : Symbol s.m s.H ≃ Stack.Letter b)
    (F : Constants K) (η : ℝ) :=
  ∃ (d : FrameData) (ε : ℝ) (n : ℕ) (t : Fin n → Tube d),
    0 < ε ∧ (∀ x ∈ d.W, ContDiffAt ℝ 2 d.p x) ∧
    ∀ g : d.Field, g.Tracks d.p →
      Close d.W ε d.p g.F → Close d.W ε d.X (read g.X) → Close d.W ε d.Y (read g.Y) →
      (∀ j, (t j).Controlled g) →
      ∀ q : ℚ, ∃ W : d.Windows,
        Nonempty (Sections (W.chart g q) F (sample g W F η) s f η)

def Geometry (K : ℝ) :=
  ∃ (s : WindowCode.System) (b : ℕ) (f : Symbol s.m s.H ≃ Stack.Letter b),
    Numbered f ∧ ∃ R : Choices K (b+1) (Padding.clock s.c), Assembled s f R.C R.η

theorem geometry_of_sections (hK : 1 < K)
    (h : ∀ (s : WindowCode.System), WindowCode.Specification s →
      ∀ (b : ℕ) (f : Symbol s.m s.H ≃ Stack.Letter b), Numbered f →
      ∀ R : Choices K (b+1) (Padding.clock s.c),
        Width b (Parameter.base ^ R.C.m) R.η → Assembled s f R.C R.η) :
    Geometry K := by
  obtain ⟨s,hs⟩ := WindowCode.lemma_4_2
  obtain ⟨b,f,hf⟩ := hs.numbered
  obtain ⟨R⟩ := choices hK (b+1) _ hs.strict
  exact ⟨s,b,f,hf,R,h s hs b f hf R (port_width R)⟩

theorem Geometry.scheduled (hg : Geometry K) :
    ∃ (P : Chart) (F : Constants K) (r : ℚ), 0 < (r:ℝ) ∧ F.w = 2*Real.pi*(r:ℝ) ∧
      (∃ c : Padding.Cost, Primrec₂ c ∧ F.T = Padding.clock c) ∧ P.Sound F ∧ P.Arcs F := by
  obtain ⟨s,b,f,hf,R,d,ε,n,t,he,hp,hw⟩ := hg
  obtain ⟨g,q,ht,hF,hX,hY,hc,hr⟩ := gauge t hp he R.thin
  obtain ⟨W,⟨o⟩⟩ := hw g ht hF hX hY hc q
  obtain ⟨a,ha⟩ := hr W
  obtain ⟨k⟩ := o.physical (port_width R) hf R.times
  rw [← ha] at k
  exact ⟨_,_,R.r,R.positive,R.width,⟨s.c,s.hc,R.times⟩,k.chart (R := a) R.times⟩

theorem Geometry.chart (hg : Geometry K) :
    ∃ (P : Chart) (F : Constants K) (r : ℚ), 0 < (r:ℝ) ∧ F.w = 2*Real.pi*(r:ℝ) ∧
      P.Sound F ∧ P.Arcs F := by
  obtain ⟨P,F,r,hr,hw,_,h⟩ := hg.scheduled
  exact ⟨P,F,r,hr,hw,h⟩


end Stability.Radial.Lift.Chart
