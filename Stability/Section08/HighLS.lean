import Stability.Section08.OddLS
import Stability.Section08.Flip
import Stability.Section08.FlipPrint

/-! # Uniform thresholds for homogeneous LS, including even degrees

Multiplication by one frozen coordinate raises the degree by one.
It preserves LS here because the odd fields are stable in reverse
time on both answers of the reduction. -/
noncomputable section
namespace Stability.Uniform
open Plane

def EncodesFinite (n d : ℕ) :=
  ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
    Poly.Domain n d (g e) ∧ Homogeneous d (Poly.field n (g e)) ∧
      (ODE.LS (Poly.field n (g e)) ↔ Index.FiniteSection e)

theorem EncodesFinite.complete {m n d : ℕ} (h : EncodesFinite m d)
    (hn : m ≤ n) (hd : 0 < d) :
    CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
      (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨u,hu,hu'⟩ := pad hn hd
  refine ⟨Poly.homogeneous_upper n d,
    hard_of_complete_index Index.finite_complete (hu.to_comp.comp hg.to_comp) (fun e => ?_)⟩
  obtain ⟨hv,hh,hs⟩ := hg' e
  obtain ⟨hv',hh',hs'⟩ := hu' (g e) hv hh
  exact ⟨⟨hv',hh'⟩,hs'.trans hs⟩

theorem adjacent_degrees :
    ∃ n d₀ : ℕ, 1 ≤ d₀ ∧ ∀ d ≥ d₀, Odd d →
      EncodesFinite n d ∧ EncodesFinite (n+1) (d+1) := by
  obtain ⟨n,d₀,hpos,h⟩ := odd_family
  refine ⟨n,d₀,hpos,fun d hd ho => ?_⟩
  obtain ⟨g,hg,hg'⟩ := h d hd ho
  obtain ⟨v,hv,hv'⟩ := flip_print (n := n) (d := d) (hpos.trans hd)
  refine ⟨⟨g,hg,fun e => ?_⟩,v ∘ g,hv.comp hg,fun e => ?_⟩
  · obtain ⟨ha,hb,_,hs⟩ := hg' e
    exact ⟨ha,hb,hs⟩
  obtain ⟨ha,hb,hr,hs⟩ := hg' e
  obtain ⟨h₁,h₂,h₃⟩ := hv' _ ha hb
  exact ⟨h₁,h₂,h₃.trans ((Flip.iff_both _).trans
    ⟨fun h => hs.mp h.1,fun h => ⟨hs.mpr h,hr⟩⟩)⟩

theorem homogeneous_high_ls :
    ∃ n₀ d₀ : ℕ, ∀ n ≥ n₀, ∀ d ≥ d₀,
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨n₀,d₀,hpos,h⟩ := adjacent_degrees
  refine ⟨n₀+1,d₀+1,fun n hn d hd => ?_⟩
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨a,ha⟩ := he
    have he' : d = (2*(a-1)+1)+1 := by omega
    rw [he']
    exact (h _ (by omega : d₀ ≤ 2*(a-1)+1) ⟨a-1,rfl⟩).2.complete hn (by omega)
  exact (h d (by omega) ho).1.complete (by omega) (by omega)

end Stability.Uniform
