import Stability.AppendixA.WindowTheorem
import Stability.AppendixA.WireContents

/-! Unmatched writes certify both the contents and the provenance
of each display on the very execution being inspected. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


variable {m b : ℕ} {H : Type} {s : System}

def Visible (f : Symbol m H ≃ Stack.Letter b) (t : Sheet m H) (j : ℕ) :=
  ∃ c : List ℕ, c.length = j ∧
    (∀ k : Fin (c ++ [1]).length, Stack.digit (tapeCode f t true k.val) = (c ++ [1]).get k) ∧
    (∀ k : Fin (c ++ [2]).length, Stack.digit (tapeCode f t false k.val) = (c ++ [2]).get k)

def Displays (p : Circuit m H) (f : Symbol m H ≃ Stack.Letter b)
    (q : p.Q) (u : Sheet m H) (w : Log m H) (r : p.Q) (v : Sheet m H) (i : Bool) (j : ℕ) :=
  ∃ a z, w = a ++ pause (some i) :: z ∧ Quiet a ∧ Quiet z ∧
    Stack.Sentinels (moves f a) j ∧
    ∃ q' r' t, Wire.Path p.edge q u a q' t ∧ p.edge q' (pause (some i)) r' ∧
      Wire.Path p.edge r' t z r v ∧ Visible f t j

theorem inspections (f : Symbol s.m s.H ≃ Stack.Letter b) (hf : Numbered f)
    {u v : Sheet s.m s.H} {w : Log s.m s.H} {j n : ℕ}
    (he : Wire.Epoch (graph s) u w v) (hr : Reports s w j n) :
    ∃ a z q t, w = a ++ z ∧
      Displays (graph s) f (graph s).start u a q t false j ∧
      Displays (graph s) f q t z (graph s).stop v true (j+Padding.clock s.c j n) := by
  obtain ⟨a,z,rfl,ha,hz⟩ := hr
  obtain ⟨q,t,ea,ez⟩ := Wire.Path.divide (epoch_iff.mp he)
  exact ⟨a,z,q,t,rfl,Wire.contents (p := graph s) ea ha f hf,Wire.contents (p := graph s) ez hz f hf⟩


end Stability.WindowCode

