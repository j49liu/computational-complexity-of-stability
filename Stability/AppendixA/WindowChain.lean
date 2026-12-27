import Stability.AppendixA.WindowGraph

/-! Consecutive physical runs must agree on the entire decoded
boundary, including all tape cells outside the current window. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


open Rates.Universal

variable {s : System}

theorem chain (u : ℕ → Sheet s.m s.H) (w : ℕ → Log s.m s.H)
    (he : ∀ i, Wire.Epoch (graph s) (u i) (w i) (u (i+1))) :
    ∃ j n, ¬U j n ∧ ∀ i, (∃ x, Encodes (u i) x ∧ x.1 = j ∧ x.2.1 = n) ∧
      Reports s (w i) j n := by
  choose X Y hx hy hr ht using fun i => forward (he i)
  have ha (i : ℕ) : ∃ t, Unary.Epoch (Unary.program s.a s.b s.d) (X i) (X (i+1)) t := by
    rw [← (hy i).unique (hx (i+1))]
    exact ht i
  obtain ⟨hi,hn⟩ := s.interpreter.negative X ha
  refine ⟨_,_,hn,fun i => ⟨⟨_,hx i,hi i⟩,?_⟩⟩
  rw [← (hi i).1,← (hi i).2]
  exact hr i


end Stability.WindowCode

