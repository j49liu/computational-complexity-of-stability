import Stability.Section08.CubicSource
import Stability.Section08.EvenRaise

/-! # Two starting degrees suffice for the full degree range

TensorFinal constructs the required cubic family and applies the
classification below to obtain the full degree range. -/
noncomputable section
namespace Stability.Uniform
open Plane

theorem EncodesFinite.raise {n d : ℕ} (h : EncodesFinite n d) (hd : 0 < d) (a : ℕ) :
    EncodesFinite (n+1) (d+2*a) := by
  obtain ⟨g,hg,hg'⟩ := h
  obtain ⟨p,hp,hp'⟩ := raise_even (n := n) hd a
  refine ⟨p ∘ g,hp.comp hg,fun e => ?_⟩
  obtain ⟨hv,hh,hs⟩ := hg' e
  obtain ⟨hv',hh',hs'⟩ := hp' (g e) hv hh
  exact ⟨hv',hh',hs'.trans hs⟩

theorem from_three_four {n m : ℕ} (hc : EncodesFinite n 3) (hq : EncodesFinite m 4) :
    ∀ l ≥ max n m + 1, ∀ d ≥ 3,
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain l d i ∧ Homogeneous d (Poly.field l i))
        (fun i => ODE.LS (Poly.field l i)) := by
  intro l hl d hd
  rcases Nat.even_or_odd d with ⟨a,ha⟩ | ⟨a,ha⟩
  · rw [show d = 4 + 2*(a-2) by omega]
    exact (hq.raise (by decide) (a-2)).complete (by omega) (by omega)
  rw [show d = 3 + 2*(a-1) by omega]
  exact (hc.raise (by decide) (a-1)).complete (by omega) (by omega)

theorem Balance.Source.classification {n : ℕ} (h : Balance.Source n) :
    ∀ m ≥ n + 2, ∀ d ≥ 3,
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain m d i ∧ Homogeneous d (Poly.field m i))
        (fun i => ODE.LS (Poly.field m i)) := by
  obtain ⟨hc,hq⟩ := h.both
  exact fun m hm => from_three_four hc hq m (by omega)

end Stability.Uniform
