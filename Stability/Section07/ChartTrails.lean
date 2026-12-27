import Stability.Section07.ChartTubes
import Stability.Section06.PeriodTrail
import Stability.Section06.PeriodChartAgreement
import Stability.Section06.PeriodChartGenerators

/-! # Reading the prefixes actually written on the prescribed loops -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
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

open Stability.Period.Routing.Chart (Generators quarter_generators tracked_network)
open Stability.Unary (Boundary Device Interpreter)
open Stability.Counter.Print
namespace FrameData
variable {s : FrameData} {J : Type} [Finite J]
abbrev Basis := Generators (1/4) (1/4)

/-- The trace consists of genuine passages with real port bounds.
Its terminal test is entirely combinatorial. -/
def Written (g : Basis) (f : s.Field) (W : s.Windows) (F : Constants K)
    (η : ℝ) (y : U) (j : ℕ) :=
  y ∈ W.A ∪ W.B ∧ ∃ (b : ℕ) (x : U) (w : List (Stack.Move b)),
    f.Trail s.p g.toSystem η F.m x w y ∧ Stack.Sentinels w j

theorem tracked (g : Basis) (t : J → Tube s) (ha : s.action = g.actions)
    (hp : ∀ x ∈ s.W, ContDiffAt ℝ 2 s.p x) {ε η : ℝ} (he : 0 < ε)
    (hη : η < F.δ/1000) :
    ∃ (f : s.Field) (q : ℚ), f.Tracks s.p ∧
      Close s.W ε s.p f.F ∧ Close s.W ε s.X (read f.X) ∧ Close s.W ε s.Y (read f.Y) ∧
      (∀ j, (t j).Controlled f) ∧
      ∀ W : s.Windows, ∃ R : Reading (W.chart f q) F, R.seen = Written g f W F η := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have hlt : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)
  obtain ⟨δ,hd,h₀,h₁⟩ := ((uniform t).and (hpos.and hlt)).exists
  obtain ⟨f,q,ht,hF,hX,hY,hm⟩ := tracked_network s.paths s.compact s.covered hp s.strip
    s.smoothX s.smoothY s.directions s.work s.frames s.member s.disk F.positive F.small hη h₀
  have hc (j : J) : (t j).Controlled f := hd j f hF hX hY
  refine ⟨f,q,ht,fun x hx => (hF x hx).trans h₁,fun x hx => (hX x hx).trans h₁,
    fun x hx => (hY x hx).trans h₁,hc,fun W => ⟨⟨Written g f W F η,?_⟩,rfl⟩⟩
  rintro y j ⟨hy,b,x,w,hw,hs⟩
  obtain ⟨l,u,v,rfl,hu,hv,hu',hv'⟩ := hw.sentinels ht (by linarith [F.small]) hs
  have hy' := W.vertices hy
  have hb : s.p y .base = 1 := by rw [hy'.2,s.base]
  rw [← ha] at hu' hv'
  exact hm y hy'.1 (W.plane _ hy) hb _ u v l
    (show 0 < Parameter.base ^ F.m by linarith [F.large]) hu hv hu' hv'

end FrameData
end Chart
end Stability.Radial.Lift
