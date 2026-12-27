import Stability.Section06.PeriodTubePassage
import Stability.Section07.ChartSimulation

/-! # A common approximation tolerance for the entire finite network -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

open Stability.Period (Actions Law)
open Stability.Period.Routing (Paths Close)
open Stability.Period.Routing.Cross (Form)
open Stability.Period.Routing.Chart (Z Frame Negative Constant Realized calibrate_sections)

open Stability.Period.Routing.Chart.Tube (Box Data error Smooth recovery smooth_realized)
open Stability.Period.Section (Control)
namespace FrameData

structure Tube (s : FrameData) where
  ι : Box → U
  decode : Data → Period.Section.E
  range : Set Box
  time : Set ℝ
  box : Set Period.Section.E
  radius : ℝ
  compact : IsCompact range
  smooth : ∀ x ∈ range, ContDiffAt ℝ 1 ι x
  within : MapsTo ι range s.W
  regular : ∀ x ∈ range, ContDiffAt ℝ 1 decode (Period.Routing.Chart.Tube.input
    (Period.Routing.Chart.Tube.center ι s.p s.X s.Y x))
  openTime : IsOpen time
  openBox : IsOpen box
  convex : Convex ℝ box
  positive : 0 < radius
  contains : time ×ˢ box ⊆ range
  exactCode : ∀ x ∈ time ×ˢ box, error ι decode s.p s.X s.Y x = 0

variable {s : FrameData} {J : Type} [Finite J]

def Tube.Controlled (t : Tube s) (f : s.Field) :=
  Control t.time t.box (error t.ι t.decode f.F (read f.X) (read f.Y)) t.radius

theorem Tube.uniform (t : Tube s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ f : s.Field,
      Close s.W ε s.p f.F → Close s.W ε s.X (read f.X) → Close s.W ε s.Y (read f.Y) →
        t.Controlled f := by
  have h : Smooth s.W s.p s.X s.Y :=
    ⟨fun x hx => s.paths.smooth x (s.covered hx),s.smoothX,s.smoothY⟩
  obtain ⟨δ,hδ,hr⟩ := recovery t.compact t.smooth t.within h t.regular
    t.openTime t.openBox t.convex t.positive t.contains t.exactCode
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε he
  intro f hF hX hY
  exact hr _ _ _ (smooth_realized f) (fun x hx => (hF x hx).trans he)
    (fun x hx => (hX x hx).trans he) (fun x hx => (hY x hx).trans he)

theorem uniform (t : J → Tube s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, ∀ f : s.Field,
      Close s.W ε s.p f.F → Close s.W ε s.X (read f.X) → Close s.W ε s.Y (read f.Y) →
        (t j).Controlled f :=
  eventually_all.mpr fun j => (t j).uniform

theorem all_tubes (t : J → Tube s) {ε η : ℝ} (he : 0 < ε) (hη : η < F.δ/1000) :
    ∃ (f : s.Field) (q : ℚ), Accurate f ε ∧ (∀ j, (t j).Controlled f) ∧
      ∀ W : s.Windows, ∃ R : Reading (W.chart f q) F, R.seen = Prefix W f F η := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
  obtain ⟨δ,hd,h₀,h₁⟩ := ((uniform t).and (hpos.and hlt)).exists
  obtain ⟨f,q,hf,hr⟩ := approximate s (show 0 < δ from h₀) hη
  refine ⟨f,q,?_,fun j => hd j f hf.map hf.first hf.second,hr⟩
  exact ⟨fun x hx => (hf.map x hx).trans h₁,fun x hx => (hf.first x hx).trans h₁,
    fun x hx => (hf.second x hx).trans h₁,hf.unique,hf.same⟩

end FrameData
end Chart
end Stability.Radial.Lift
