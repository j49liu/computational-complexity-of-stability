import Stability.Section07.ChartCircuits

/-! # The remaining finite network construction

The program, the six generators and the length function can all be
fixed before choosing the growth bound and the width of the ports. -/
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

structure Kit where
  m : ℕ
  k : ℕ
  c : Padding.Cost
  effective : Primrec₂ c
  A : Type
  B : Type
  C : Type
  H : Type
  finiteA : Fintype A
  finiteB : Fintype B
  finiteC : Fintype C
  finiteH : Fintype H
  a : Device m A H
  b : Device m B H
  d : Device m C H
  valid : Interpreter a b d k c
  basis : Basis

theorem kit : Nonempty Kit := by
  obtain ⟨m,k,c,hc,A,B,C,H,hA,hB,hC,hH,a,b,d,h⟩ := Unary.interpreter
  obtain ⟨g⟩ := Period.Routing.Chart.quarter_generators
  exact ⟨⟨m,k,c,hc,A,B,C,H,hA,hB,hC,hH,a,b,d,h,g⟩⟩

def Kit.Wired (z : Kit) (F : Constants K) (η : ℝ) :=
  ∃ (s : FrameData) (ε : ℝ) (n : ℕ) (t : Fin n → Tube s),
    0 < ε ∧ s.action = z.basis.actions ∧ (∀ x ∈ s.W, ContDiffAt ℝ 2 s.p x) ∧
    ∀ f : s.Field, f.Tracks s.p →
      Period.Routing.Close s.W ε s.p f.F →
      Period.Routing.Close s.W ε s.X (read f.X) →
      Period.Routing.Close s.W ε s.Y (read f.Y) →
      (∀ j, (t j).Controlled f) →
      ∀ q : ℚ, ∃ W : s.Windows,
        Nonempty (Circuits (W.chart f q) F (Written z.basis f W F η) z.a z.b z.d z.k)

/-- This is the geometric and physical obligation, still open. -/
def Wiring (K : ℝ) :=
  ∃ (z : Kit) (l : ℕ), ∀ R : Choices K l (Padding.clock z.c),
    z.Wired R.C (R.η:ℝ)

theorem Wiring.chart (h : Wiring K) (hK : 1 < K) :
    ∃ (P : Chart) (F : Constants K) (r : ℚ), 0 < (r:ℝ) ∧ F.w = 2*Real.pi*(r:ℝ) ∧
      P.Sound F ∧ P.Arcs F := by
  obtain ⟨z,l,h⟩ := h
  obtain ⟨R⟩ := choices hK l _ z.valid.strict
  obtain ⟨s,ε,n,t,he,ha,hp,hw⟩ := h R
  obtain ⟨f,q,ht,hF,hX,hY,hc,hr⟩ := tracked z.basis t ha hp he R.thin
  obtain ⟨W,⟨o⟩⟩ := hw f ht hF hX hY hc q
  obtain ⟨a,ha⟩ := hr W
  rw [← ha] at o
  exact ⟨_,R.C,R.r,R.positive,R.width,o.chart (R := a) z.valid R.times⟩

end Chart
end Stability.Radial.Lift
