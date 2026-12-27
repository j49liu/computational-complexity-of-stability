import Stability.AppendixA.WindowReplay
import Stability.AppendixA.WindowChain
import Stability.AppendixA.WireInfinite

/-! Cut an arbitrary recurrent run at every success, and realize
a two-sided recurrent run with one common capacity on negative inputs. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


open Rates.Universal
variable (s : System)

def Recurs (h : InfiniteRun (graph s)) :=
  ∃ j n, ¬U j n ∧ ∃ cut : ℕ → ℕ, ∃ w : ℕ → Log s.m s.H,
    (StrictMono cut ∧ ∀ i, h.b i = true ↔ ∃ k, cut k = i+1) ∧
    ∀ k, Wire.Epoch (graph s) (h.x (cut k)) (w k) (h.x (cut (k+1))) ∧
      (w k).length+1 = cut (k+1) - cut k ∧
      (∀ i : Fin (w k).length, (w k).get i = h.c (cut k + i.val)) ∧
      (∃ x, Encodes (h.x (cut k)) x ∧ x.1 = j ∧ x.2.1 = n) ∧ Reports s (w k) j n

theorem recurs (h : InfiniteRun (graph s)) : Recurs s h := by
  obtain ⟨cut,w,hc,hw⟩ := h.epochs
  obtain ⟨j,n,hn,hr⟩ := chain (s := s) (fun k => h.x (cut k)) w (fun k => (hw k).1)
  exact ⟨_,_,hn,cut,w,hc,fun k => ⟨(hw k).1,(hw k).2.1,(hw k).2.2,hr k⟩⟩

theorem two_sided (j n : ℕ) (hn : ¬U j n) :
    ∃ u : ℤ → Sheet s.m s.H, ∀ i, ∃ w, w.length+1 ≤ s.bound*(Padding.clock s.c j n+1)^2 ∧
      Wire.Epoch (graph s) (u i) w (u (i+1)) ∧ Reports s w j n := by
  obtain ⟨X,hX⟩ := s.interpreter.positive j n hn
  refine ⟨fun i => image s (s.width*(Padding.clock s.c j n+1)) (X i),fun i => ?_⟩
  obtain ⟨hx,hy,_,_,he⟩ := hX i
  simpa only [hx,hy] using replay (s := s) he


end Stability.WindowCode

