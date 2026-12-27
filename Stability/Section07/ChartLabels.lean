import Stability.Section07.ChartChain
import Stability.AppendixA.UnaryInterpreter

/-! # Identification of the two inspection lengths from a single run

The physical inspection is specified on occurrences in the program,
independently of the clock or the indices carried by the tape. -/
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

def Shows (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (u w : Boundary) (t j l : ℕ) :=
  ∃ z, w.2.2 = Unary.patch u.2.2 z ∧
    Unary.Visits a b d (Unary.enter u) (Unary.label w.1 w.2.1 z) j l t

theorem shows (g : Interpreter a b d k c) (ht : F.T = Padding.clock c)
    (h : Unary.Epoch (program a b d) u w t) :
    Shows a b d u w t u.1 (F.T u.1 u.2.1) ∧ t ≤ k*(F.T u.1 u.2.1+1) := by
  obtain ⟨z,he,hz⟩ := h
  obtain ⟨j,n,u',w',hu,hw,hv,hs,_⟩ := g.complete _ _ _ he
  have e : ((u.1,u.2.1,Unary.sample u.2.2) : Unary.Job) = (j,n,u') := Unary.write_inj hu
  have h₁ := congrArg Prod.fst e
  have h₂ := congrArg (fun x : Unary.Job => x.2.1) e
  have eq : Unary.label w.1 w.2.1 z = Unary.label j n w' := Unary.start_inj m H hw
  rw [ht]
  change u.1 = j at h₁
  change u.2.1 = n at h₂
  subst j n
  exact ⟨⟨z,hz,by rw [eq]; exact hv⟩,hs⟩

structure Reading (P : Chart) (F : Constants K) where
  seen : U → ℕ → Prop
  measure : ∀ x j, seen x j → |read P.D x/scale F j - 1| < F.δ/40

variable {R : P.Reading F} {record : U → Boundary}

def Outbound (P : Chart) (seen : U → ℕ → Prop) (a : Device m A H) (b : Device m B H)
    (d : Device m C H) (record : U → Boundary) :=
  ∀ v x y, P.Epoch v x y →
    ∃ t, Unary.Epoch (program a b d) (record (v x)) (record (v y)) t ∧
      ∀ j l, Shows a b d (record (v x)) (record (v y)) t j l →
        (∃ s ∈ Icc x y, v s ∈ P.A ∧ seen (v s) j) ∧
        ∃ s ∈ Ioo x y, v s ∈ P.B ∧ seen (v s) (j+l)

theorem Outbound.labels (o : Outbound P R.seen a b d record) (g : Interpreter a b d k c)
    (ht : F.T = Padding.clock c) (h : P.Epoch v x y) :
    P.Display F (record (v x)).1 (record (v x)).2.1 v x y := by
  obtain ⟨t,he,hm⟩ := o v x y h
  obtain ⟨⟨s,hs,h₁,h₂⟩,⟨r,hr,h₃,h₄⟩⟩ := hm _ _ (shows g ht he).1
  exact ⟨⟨s,hs,h₁,R.measure _ _ h₂⟩,r,hr,h₃,R.measure _ _ h₄⟩

theorem Outbound.sound (o : Outbound P R.seen a b d record) (g : Interpreter a b d k c)
    (ht : F.T = Padding.clock c) : P.Sound F := by
  refine ⟨fun v x y h => ⟨_,_,o.labels g ht h⟩,fun v s _ hs => ?_⟩
  let X (i : ℕ) := record (v (s i))
  have hr (i : ℕ) : ∃ t, Unary.Epoch (program a b d) (X i) (X (i+1)) t := by
    obtain ⟨t,he,_⟩ := o _ _ _ (hs i)
    exact ⟨t,he⟩
  obtain ⟨hc,hn⟩ := g.negative X hr
  refine ⟨_,_,hn,fun i => ?_⟩
  rw [← (hc i).1,← (hc i).2]
  exact o.labels g ht (hs i)

end Chart
end Stability.Radial.Lift
