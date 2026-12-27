import Stability.Section07.ChartGauge
import Stability.Section07.RationalChoices

/-! # The remaining pointwise geometric problem

The simulator relates finite chart passages to finite logical programs.
Only the actual prefix and its two bounded real tails need to be supplied.
All choices of scale, calibration and clock, and the resulting statements
about infinite or signed trajectories, are dealt with separately. -/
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

open Stability.Unary (Boundary Device program Interpreter)
open Stability.Counter.Print
variable {m k : ℕ} {A B C H : Type} {a : Device m A H} {b : Device m B H}
    {d : Device m C H} {c : Padding.Cost} {u w : Boundary} {t l j : ℕ}

open FrameData

/-- A simulation at a fixed approximation. The prefix conditions
are independent of the choice of rational gauge. -/
def Simulates {s : FrameData} (f : s.Field) (F : Constants K) (η : ℝ)
    (a : Device m A H) (b : Device m B H) (d : Device m C H) :=
  ∀ q : ℚ, ∃ (W : s.Windows) (record : U → Boundary) (code : Boundary → U) (L : ℝ) (p : ℕ),
    0 < L ∧ Outbound (W.chart f q) (Prefix W f F η) a b d record ∧
    Overhead (W.chart f q) F (Prefix W f F η) a b d code L p

def Simulation (F : Constants K) (η : ℝ)
    (a : Device m A H) (b : Device m B H) (d : Device m C H) :=
  ∃ (s : FrameData) (ε : ℝ), 0 < ε ∧
    ∀ f : s.Field, Accurate f ε → Simulates f F η a b d

theorem Simulation.chart {η : ℝ} (h : Simulation F η a b d)
    (hs : η < F.δ/1000) (g : Interpreter a b d k c) (ht : F.T = Padding.clock c) :
    ∃ P : Chart, P.Sound F ∧ P.Arcs F := by
  obtain ⟨s,ε,he,h⟩ := h
  obtain ⟨f,q,hf,hm⟩ := approximate s he hs
  obtain ⟨W,record,code,L,p,hL,ho,hr⟩ := h f hf q
  obtain ⟨R,hR⟩ := hm W
  rw [← hR] at ho hr
  exact ⟨_,ho.sound (R := R) g ht,hr.arcs (R := R) hL g ht⟩

/-- The alphabet bound may depend on the fixed program. -/
def Assembly (K : ℝ) :=
  ∀ {m k : ℕ} {c : Padding.Cost} {A B C H : Type} [Fintype A] [Fintype B]
    [Fintype C] [Fintype H] {a : Device m A H} {b : Device m B H} {d : Device m C H},
    Primrec₂ c → Interpreter a b d k c →
    ∃ alphabet : ℕ, ∀ r : Choices K alphabet (Padding.clock c),
      Simulation r.C (r.η:ℝ) a b d

theorem Assembly.chart (h : Assembly K) (hK : 1 < K) :
    ∃ (P : Chart) (F : Constants K) (r : ℚ), 0 < (r:ℝ) ∧ F.w = 2*Real.pi*(r:ℝ) ∧
      P.Sound F ∧ P.Arcs F := by
  obtain ⟨m,k,c,hc,A,B,C,H,_,_,_,_,a,b,d,g⟩ := Unary.interpreter
  obtain ⟨l,h⟩ := h hc g
  obtain ⟨r⟩ := choices hK l _ g.strict
  obtain ⟨P,ho,hr⟩ := (h r).chart r.thin g r.times
  exact ⟨P,r.C,r.r,r.positive,r.width,ho,hr⟩

end Chart
end Stability.Radial.Lift
