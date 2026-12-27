import Stability.Section07.ChartTrails
import Stability.AppendixA.TransferRecurrence

/-! # A local criterion in terms of completed two-stack blocks

Neither a label for an infinite itinerary nor an estimate for the
measured scale is required of the local physical construction. -/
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

structure Circuits (P : Chart) (F : Constants K) (seen : U → ℕ → Prop)
    (a : Device m A H) (b : Device m B H) (d : Device m C H) (k : ℕ) where
  record : U → Boundary
  code : Boundary → U
  L : ℝ
  pos : 0 < L
  power : ℕ
  forward : ∀ v x y, P.Epoch v x y →
    let u := record (v x)
    (∃ i, Unary.Cycle a b d u (record (v y)) i) ∧
    (∃ s ∈ Icc x y, v s ∈ P.A ∧ seen (v s) u.1) ∧
    ∃ s ∈ Ioo x y, v s ∈ P.B ∧ seen (v s) (u.1 + F.T u.1 u.2.1)
  replay : ∀ (u w : Boundary) (i : ℕ), i ≤ Unary.budget k (F.T u.1 u.2.1) →
    Unary.Cycle a b d u w i →
    ∃ (D : ℝ) (v : ℝ → U), v 0 = code u ∧ v D = code w ∧ P.hit (v 0) ∧
      D ≤ timed F L power u.1 u.2.1 ∧
      (∀ s ∈ Icc 0 D, v s ∈ P.C) ∧
      (∀ s ∈ Icc 0 D, HasDerivWithinAt v (P.G (v s)) (Icc 0 D) s) ∧
      (∃ s ∈ Ioo 0 D, v s ∈ P.B) ∧
      (∀ s ∈ Icc 0 D, v s ∈ P.A → seen (v s) u.1) ∧
      (∀ s ∈ Icc 0 D, v s ∈ P.B → seen (v s) (u.1 + F.T u.1 u.2.1))

variable {R : P.Reading F}

theorem Shows.unique {j' l' : ℕ} (h : Shows a b d u w t j l)
    (h' : Shows a b d u w t j' l') : j = j' ∧ l = l' := by
  obtain ⟨_,_,hu⟩ := h
  obtain ⟨_,_,hv⟩ := h'
  exact hu.unique hv

theorem Circuits.chart (o : Circuits P F R.seen a b d k)
    (g : Interpreter a b d k c) (ht : F.T = Padding.clock c) : P.Sound F ∧ P.Arcs F := by
  have hout : Outbound P R.seen a b d o.record := by
    intro v x y he
    obtain ⟨hi,h₁,h₂⟩ := o.forward _ _ _ he
    obtain ⟨t,hw⟩ := g.cycle_iff.mp hi
    refine ⟨t,hw,fun j l hs => ?_⟩
    obtain ⟨rfl,rfl⟩ := hs.unique (shows g ht hw).1
    exact ⟨h₁,h₂⟩
  have back : Overhead P F R.seen a b d o.code o.L o.power := by
    intro u w t he
    obtain ⟨i,_,hi,h⟩ := g.cycle he
    rw [← ht] at hi
    obtain ⟨D,v,h₀,h₁,hf,hd,hl,hm,hb,ha,hb'⟩ := o.replay u w i hi h
    refine ⟨D,v,h₀,h₁,hf,hd.trans ?_,hl,hm,hb,fun j l hs => ?_⟩
    · apply mul_le_mul_of_nonneg_left _ o.pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) t]) _
    obtain ⟨rfl,rfl⟩ := hs.unique (shows g ht he).1
    exact ⟨ha,hb'⟩
  exact ⟨hout.sound g ht,back.arcs o.pos g ht⟩

end Chart
end Stability.Radial.Lift
