import Stability.Section07.ChartDrawing

/-! # The two reductions from smooth data fixed before approximation -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Routing.Cross (eval)
open FrameData
variable {K η : ℝ} {F : Constants K} {d : FrameData} {m b : ℕ} {H : Type}
  {g : d.Field} {W : d.Windows} {a : Circuit m H} {f : Symbol m H ≃ Stack.Letter b}
  {s : WindowCode.System} {c : Countdown.Devices}

theorem Embedded.assembled {f : Symbol s.m s.H ≃ Stack.Letter b}
    (v : Embedded (graph s) f F η univ) (h : Width b (Parameter.base ^ F.m) η) :
    Assembled s f F η := by
  obtain ⟨d,W,ε,he,hp,hg⟩ := v.uniform h
  refine ⟨d,ε,0,Fin.elim0,he,hp,?_⟩
  intro g ht hF hX hY _ q
  obtain ⟨u⟩ := hg g ht hF hX hY
  exact ⟨W,⟨u.sections ht h q⟩⟩

theorem Embedded.arranged {f : Symbol c.m c.H ≃ Stack.Letter b}
    (v : Embedded (Countdown.Midpoint.graph c) f F η {false})
    (h : Width b (Parameter.base ^ F.m) η) :
    Homogeneous.Arranged c f F η := by
  obtain ⟨d,W,ε,he,hp,hg⟩ := v.uniform h
  refine ⟨d,ε,0,Fin.elim0,he,hp,?_⟩
  intro g ht hF hX hY _ q
  obtain ⟨u⟩ := hg g ht hF hX hY
  exact ⟨W,⟨u.layout ht h q⟩⟩

def InterpreterDrawing (K : ℝ) :=
  ∃ (s : WindowCode.System) (b : ℕ) (f : Symbol s.m s.H ≃ Stack.Letter b),
    Numbered f ∧ ∃ R : Choices K (b+1) (Padding.clock s.c),
      Embedded (graph s) f R.C R.η univ

def CountdownDrawing :=
  ∃ (c : Countdown.Devices) (b : ℕ) (f : Symbol c.m c.H ≃ Stack.Letter b),
    Numbered f ∧ ∃ R : Choices 2 (b+1) (fun _ n => n),
      Embedded (Countdown.Midpoint.graph c) f R.C R.η {false}

theorem InterpreterDrawing.geometry (h : InterpreterDrawing K) : Geometry K := by
  obtain ⟨s,b,f,hf,R,h⟩ := h
  exact ⟨s,b,f,hf,R,h.assembled (port_width R)⟩

theorem CountdownDrawing.geometry (h : CountdownDrawing) : Homogeneous.Geometry := by
  obtain ⟨c,b,f,hf,R,h⟩ := h
  exact ⟨c,b,f,hf,R,h.arranged (Homogeneous.chart_width R)⟩

end Stability.Radial.Lift.Chart
