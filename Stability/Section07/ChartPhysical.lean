import Stability.Section07.ChartCircuits
import Stability.AppendixA.WindowReplay

/-! # A chart criterion on the physical graph

The chart reads two reports along each completed physical trace.
For replay the time bound uses the actual trace length, including its
success edge. The graph supplies the quadratic bound in the padded clock. -/

noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print Panel WindowCode
open Unary (Boundary)

variable {K : ℝ} {F : Constants K} {P : Chart} {seen : U → ℕ → Prop} {s : WindowCode.System}

structure Physical (P : Chart) (F : Constants K) (seen : U → ℕ → Prop)
    (s : WindowCode.System) where
  decode : U → Sheet s.m s.H
  encode : Sheet s.m s.H → U
  L : ℝ
  pos : 0 < L
  power : ℕ
  forward : ∀ v x y, P.Epoch v x y →
    ∃ w, Wire.Epoch (graph s) (decode (v x)) w (decode (v y)) ∧
      ∀ j n, Reports s w j n →
        (∃ z ∈ Icc x y, v z ∈ P.A ∧ seen (v z) j) ∧
        ∃ z ∈ Ioo x y, v z ∈ P.B ∧ seen (v z) (j + F.T j n)
  replay : ∀ u w v j n, Wire.Epoch (graph s) u w v → Reports s w j n →
    ∃ (D : ℝ) (z : ℝ → U), z 0 = encode u ∧ z D = encode v ∧ P.hit (z 0) ∧
      D ≤ L*((w.length : ℝ)+1)^power ∧
      (∀ r ∈ Icc 0 D, z r ∈ P.C) ∧
      (∀ r ∈ Icc 0 D, HasDerivWithinAt z (P.G (z r)) (Icc 0 D) r) ∧
      (∃ r ∈ Ioo 0 D, z r ∈ P.B) ∧
      (∀ r ∈ Icc 0 D, z r ∈ P.A → seen (z r) j) ∧
      (∀ r ∈ Icc 0 D, z r ∈ P.B → seen (z r) (j + F.T j n))

namespace Physical

/-- Only the values at valid endpoints enter the chart criterion. -/
private def boundary {m : ℕ} {H : Type} (u : Sheet m H) : Boundary :=
  Classical.epsilon (Encodes u)

private theorem boundary_eq {m : ℕ} {H : Type} {u : Sheet m H} {x : Boundary}
    (h : Encodes u x) : boundary u = x :=
  Encodes.unique (Classical.epsilon_spec (p := Encodes u) ⟨x,h⟩) h

private theorem time_bound {L : ℝ} (hL : 0 < L) {a B T : ℕ}
    (h : a+1 ≤ B*(T+1)^2) (p : ℕ) :
    L*((a:ℝ)+1)^p ≤ L*(B:ℝ)^p*((T:ℝ)+1)^(2*p) := by
  have hb : (a:ℝ)+1 ≤ (B:ℝ)*((T:ℝ)+1)^2 := by exact_mod_cast h
  rw [mul_assoc,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb p) hL.le

def circuits (o : Physical P F seen s) (ht : F.T = Padding.clock s.c) :
    Circuits P F seen s.a s.b s.d (Unary.space s.m s.K) where
  record x := boundary (o.decode x)
  code x := o.encode (WindowCode.image s (s.width*(Padding.clock s.c x.1 x.2.1+1)) x)
  L := o.L*(s.bound:ℝ)^o.power
  pos := by
    have hb : 0 < s.bound := by unfold WindowCode.System.bound; omega
    exact mul_pos o.pos (pow_pos (by exact_mod_cast hb) _)
  power := 2*o.power
  forward := by
    intro v x y he
    obtain ⟨w,hw,hs⟩ := o.forward v x y he
    obtain ⟨u,z,hu,hz,hr,ht⟩ := WindowCode.forward hw
    dsimp only
    rw [boundary_eq hu,boundary_eq hz]
    exact ⟨s.interpreter.cycle_iff.mpr ht,hs _ _ hr⟩
  replay := by
    intro u v i _ hi
    obtain ⟨t,_,he⟩ := hi.logical
    obtain ⟨hj,hn,_⟩ := s.ready.epoch he
    obtain ⟨w,hb,hw,hr⟩ := WindowCode.replay he
    obtain ⟨D,z,h₀,h₁,hf,hd,hz⟩ := o.replay _ _ _ _ _ hw hr
    refine ⟨D,z,h₀,?_,hf,hd.trans ?_,hz⟩
    · rw [← hj,← hn]
      exact h₁
    rw [timed,ht]
    exact time_bound o.pos hb _

theorem chart {R : P.Reading F} (o : Physical P F R.seen s) (ht : F.T = Padding.clock s.c) :
    P.Sound F ∧ P.Arcs F :=
  (o.circuits ht).chart s.interpreter ht

end Physical
end Stability.Radial.Lift.Chart
