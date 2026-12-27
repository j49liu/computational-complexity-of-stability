import Stability.Section07.ChartWiring
import Stability.Section07.ChartPhysical
import Stability.Section06.PeriodSegmentPort
import Stability.AppendixA.WindowTheorem

/-! Reduce the outstanding wiring hypothesis to the fixed graph of
Lemma 4.2. The alphabet, strict clock and the width inequalities are
available before constructing the embedding. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Counter.Print FrameData
open Stability.Period.Routing.Chart.Segment (Width)


open Stability.Period.Routing (read Close)
variable {K : ℝ} {b : ℕ} {s : WindowCode.System} {g : Basis}

def fixedKit (s : WindowCode.System) (g : Basis) : Kit :=
  ⟨s.m,Unary.space s.m s.K,s.c,s.hc,s.A,s.B,s.C,s.H,
    s.finiteA,s.finiteB,s.finiteC,s.finiteH,s.a,s.b,s.d,s.interpreter,g⟩

theorem port_width (R : Choices K (b+1) (Padding.clock s.c)) :
    Width b (Parameter.base ^ R.C.m) R.η := by
  refine ⟨by linarith [R.C.large],R.eta,by linarith [R.thin,R.C.small],?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using R.digits.le

def Layout (s : WindowCode.System) (g : Basis) (F : Constants K) (η : ℝ) :=
  ∃ (d : FrameData) (ε : ℝ) (n : ℕ) (t : Fin n → Tube d),
    0 < ε ∧ d.action = g.actions ∧ (∀ x ∈ d.W, ContDiffAt ℝ 2 d.p x) ∧
    ∀ f : d.Field, f.Tracks d.p →
      Close d.W ε d.p f.F → Close d.W ε d.X (read f.X) → Close d.W ε d.Y (read f.Y) →
      (∀ j, (t j).Controlled f) →
      ∀ q : ℚ, ∃ W : d.Windows,
        Nonempty (Physical (W.chart f q) F (Written g f W F η) s)

theorem Layout.wired {F : Constants K} {η : ℝ} (h : Layout s g F η)
    (ht : F.T = Padding.clock s.c) : (fixedKit s g).Wired F η := by
  obtain ⟨d,ε,n,t,he,ha,hp,hw⟩ := h
  refine ⟨d,ε,n,t,he,ha,hp,?_⟩
  intro f hf hF hX hY hc q
  obtain ⟨W,⟨o⟩⟩ := hw f hf hF hX hY hc q
  exact ⟨W,⟨o.circuits ht⟩⟩

theorem wiring_of_layout (K : ℝ)
    (h : ∀ (s : WindowCode.System), WindowCode.Specification s →
      ∀ (g : Basis) (b : ℕ) (f : Panel.Symbol s.m s.H ≃ Stack.Letter b), Panel.Numbered f →
      ∀ R : Choices K (b+1) (Padding.clock s.c),
        Width b (Parameter.base ^ R.C.m) R.η → Layout s g R.C R.η) :
    Wiring K := by
  obtain ⟨s,h₀⟩ := WindowCode.lemma_4_2
  obtain ⟨b,f,hf⟩ := h₀.numbered
  obtain ⟨g⟩ := Period.Routing.Chart.quarter_generators
  exact ⟨fixedKit s g,b+1,fun R =>
    (h s h₀ g b f hf R (port_width (s := s) R)).wired R.times⟩


end Stability.Radial.Lift.Chart

