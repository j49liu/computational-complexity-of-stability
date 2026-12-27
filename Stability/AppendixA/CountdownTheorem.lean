import Stability.AppendixA.CountdownBounds

/-! Lemma A.3. A single reversible graph with a finite countdown.
Each step checks the entire input frame and reports a freshly
written pair of words. The final zero is legal only as output. -/
namespace Stability.Countdown
open Unary Wire Panel


variable (d : Devices)

structure Specification : Prop where
  numbered : ∃ b, ∃ f : Symbol d.m d.H ≃ Stack.Letter b, Numbered f
  inspection : Located (graph d) false
  single : Avoids (graph d) true
  checks : ∀ u w v, Wire.Epoch (graph d) u w v → ∃ h, Record d u w v h
  pins : ∀ {u w v h u' w' v' h'}, Record d u w v h → Record d u' w' v' h' →
    labels w = labels w' → h = h'
  realizes : ∀ j n t, 1 ≤ n → Seen j n t → ∃ B, ∀ N ≥ B, ∀ l r : Outer d.m d.H,
    ∃ L : List (Log d.m d.H), L.length = n ∧
      Run d (tape d j n t n N l r) L (tape d j n t 0 N l r)
  stops : ∀ {u h}, Entry d u h → h.2.2.2 = 0 → ∀ w v, ¬Wire.Epoch (graph d) u w v

theorem specification : Specification d where
  numbered := Panel.number _ _
  inspection := inspection d
  single := only d
  checks := fun _ _ _ => forward
  pins := determines
  realizes := fun _ _ _ _ hs => common d hs le_rfl
  stops := fun h hz _ _ => terminal h hz

theorem lemma_A_3 : ∃ d : Devices, Specification d := by
  obtain ⟨D⟩ := devices
  exact ⟨D,specification D⟩


end Stability.Countdown

