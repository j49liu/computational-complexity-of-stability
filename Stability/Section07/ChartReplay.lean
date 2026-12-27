import Stability.Section07.ChartLabels

/-! # Lifting one successful program run at a time

A physical boundary code is only needed at completed returns. Both
the decoded run and the replay can use the same inspection relation. -/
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

variable {R : P.Reading F} {record : U → Boundary}

/-- The cost may be polynomial in the duration of the logical
computation and in the size of the padded workspace. -/
def Overhead (P : Chart) (F : Constants K) (seen : U → ℕ → Prop) (a : Device m A H) (b : Device m B H) (d : Device m C H)
    (code : Boundary → U) (L : ℝ) (p : ℕ) :=
  ∀ (u w : Boundary) (t : ℕ), Unary.Epoch (program a b d) u w t →
    ∃ (D : ℝ) (v : ℝ → U), v 0 = code u ∧ v D = code w ∧ P.hit (v 0) ∧
      D ≤ L*((t:ℝ) + (F.T u.1 u.2.1:ℝ) + 1)^p ∧
      (∀ s ∈ Icc 0 D, v s ∈ P.C) ∧
      (∀ s ∈ Icc 0 D, HasDerivWithinAt v (P.G (v s)) (Icc 0 D) s) ∧
      (∃ s ∈ Ioo 0 D, v s ∈ P.B) ∧
      ∀ j l, Shows a b d u w t j l →
        (∀ s ∈ Icc 0 D, v s ∈ P.A → seen (v s) j) ∧
        (∀ s ∈ Icc 0 D, v s ∈ P.B → seen (v s) (j+l))

variable {L : ℝ} {p : ℕ} {code : Boundary → U}

theorem cost_bound (hL : 0 < L) (ht : t ≤ k*(F.T e n+1)) :
    L*((t:ℝ) + (F.T e n:ℝ) + 1)^p ≤ timed F (L*(k+1:ℝ)^p) p e n := by
  have h : (t:ℝ) ≤ k*((F.T e n:ℝ)+1) := by exact_mod_cast ht
  rw [timed,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hL.le
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem Overhead.arc (o : Overhead P F R.seen a b d code L p) (hL : 0 < L)
    (g : Interpreter a b d k c) (ht : F.T = Padding.clock c)
    (he : Unary.Epoch (program a b d) u w t) (hj : u.1 = e) (hn : u.2.1 = n) :
    ∃ Z : P.Arc F e n, Z.path 0 = code u ∧ Z.path Z.D = code w ∧
      Z.D ≤ timed F (L*(k+1:ℝ)^p) p e n := by
  subst e n
  obtain ⟨D,v,h₀,h₁,hf,hd,hl,hm,hi,hv⟩ := o u w t he
  obtain ⟨hs,hb⟩ := shows g ht he
  obtain ⟨ha,hb'⟩ := hv _ _ hs
  exact ⟨⟨D,v,hf,hl,hm,hi,fun s h x => R.measure _ _ (ha s h x),
    fun s h x => R.measure _ _ (hb' s h x)⟩,h₀,h₁,hd.trans (cost_bound hL hb)⟩

theorem Overhead.arcs (o : Overhead P F R.seen a b d code L p) (hL : 0 < L)
    (g : Interpreter a b d k c) (ht : F.T = Padding.clock c) : P.Arcs F := by
  refine ⟨L*(k+1:ℝ)^p,by positivity,p,fun e n hn => ?_⟩
  obtain ⟨X,hX⟩ := g.positive e n hn
  have hh (i : ℤ) : ∃ Z : P.Arc F e n, Z.path 0 = code (X i) ∧
      Z.path Z.D = code (X (i+1)) ∧ Z.D ≤ timed F (L*(k+1:ℝ)^p) p e n := by
    obtain ⟨he,hj,t,_,h⟩ := hX i
    exact o.arc hL g ht h he hj
  choose Z hz hw hb using hh
  exact ⟨⟨Z,fun i => (hw i).trans (hz (i+1)).symm,hb⟩⟩

end Chart
end Stability.Radial.Lift
