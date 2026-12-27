import Stability.AppendixA.WindowExecution

/-! Lemma 4.2. A single reversible graph checks each epoch,
including both fresh displays, the moving head and its three cells.
The bound on a bi-infinite execution counts the idle success edge. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


open Rates.Universal

structure Specification (s : System) : Prop where
  numbered : ∃ b, ∃ f : Symbol s.m s.H ≃ Stack.Letter b, Numbered f
  sites : ∀ i, Located (graph s) i
  strict : ∀ j, StrictMono (Padding.clock s.c j)
  large : ∀ j n, j+n+10 < Padding.clock s.c j n
  checks : ∀ u w v, Wire.Epoch (graph s) u w v →
    ∃ x y, Encodes u x ∧ Encodes v y ∧ Reports s w x.1 x.2.1 ∧
      ∃ t, Unary.Epoch (Unary.program s.a s.b s.d) x y t
  negative : ∀ h : InfiniteRun (graph s), Recurs s h
  positive : ∀ j n, ¬U j n →
    ∃ u : ℤ → Sheet s.m s.H, ∀ i, ∃ w, w.length+1 ≤ s.bound*(Padding.clock s.c j n+1)^2 ∧
      Wire.Epoch (graph s) (u i) w (u (i+1)) ∧ Reports s w j n

theorem specification (s : System) : Specification s where
  numbered := Panel.number _ _
  sites := inspection s
  strict := s.interpreter.strict
  large := s.interpreter.large
  checks := fun _ _ _ => forward
  negative := recurs s
  positive := two_sided s

theorem lemma_4_2 : ∃ s : System, Specification s := by
  obtain ⟨s⟩ := system
  exact ⟨s,specification s⟩


end Stability.WindowCode

