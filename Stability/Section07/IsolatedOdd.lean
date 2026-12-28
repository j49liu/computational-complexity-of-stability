import Stability.AppendixD.Geometry.Padding
import Stability.AppendixD.Geometry.Periodic
import Stability.Section01.IsolatedLocal
import Stability.Section04.AttractionConstruction

/-!
# Isolated homogeneous inputs of odd degree

The reduction in four dimensions and its degree threshold are the
inputs to the dimension extension. Each new coordinate follows the
odd power equation. The resulting reduction retains all orbit promises.
-/
noncomputable section
namespace Stability.Isolation
open Plane MeasureTheory PowerPadding

def HomogeneousInput (n d i : ℕ) : Prop :=
  Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧ OnlyZero (Poly.field n i)

def OddOrbits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
    (F : E → E) : Prop :=
  BoundedSolutions F ∧ (∀ᵐ x, ODE.Basin F x) ∧ PeriodicNear F

def OddFamily (n d : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    HomogeneousInput n d (g e) ∧ OddOrbits (Poly.field n (g e)) ∧
    (ODE.LS (Poly.field n (g e)) ↔ Index.FiniteSection e)

variable {n m d : ℕ}

theorem OddFamily.succ (h : OddFamily n d) (hd : Odd d) : OddFamily (n+1) d := by
  obtain ⟨g,hg,ha⟩ := h
  refine ⟨index n d ∘ g,(index_pr n d).to_comp.comp hg,fun e => ?_⟩
  obtain ⟨⟨hi,hh,hz⟩,⟨hb,hb',hp⟩,hs⟩ := ha e
  refine ⟨⟨Homogeneous.extension_domain hd.pos hi hh,Homogeneous.homogeneous_lift hh,?_⟩,?_,
    (tests hd n (g e)).1.trans hs⟩
  · rw [Function.comp_apply,realizes]
    exact hz.odd
  rw [Function.comp_apply,realizes]
  exact ⟨hb.odd hd,ae_basin_odd hb' hd,hp.odd hd⟩

theorem OddFamily.extend (h : OddFamily n d) (hd : Odd d) (hn : n ≤ m) :
    OddFamily m d := by
  induction m, hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.succ hd

theorem OddFamily.complete (h : OddFamily n d) :
    CompleteOn Scalar.SigmaTwo (HomogeneousInput n d) (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨g,hg,ha⟩ := h
  obtain ⟨A,hA,hp⟩ := Poly.homogeneous_upper n d
  exact ⟨⟨A,hA,fun i hi => hp i ⟨hi.1,hi.2.1⟩⟩,
    hard_of_complete_index Index.finite_complete hg (fun e => ⟨(ha e).1,(ha e).2.2⟩)⟩

/-- The same classification holds if all the extra dynamical conclusions
are imposed as promises on the input. -/
theorem OddFamily.complete_with_orbits (h : OddFamily n d) :
    CompleteOn Scalar.SigmaTwo
      (fun i => HomogeneousInput n d i ∧ OddOrbits (Poly.field n i))
      (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨A,hA,hp⟩ := h.complete.1
  obtain ⟨g,hg,ha⟩ := h
  exact ⟨⟨A,hA,fun i hi => hp i hi.1⟩,hard_of_complete_index Index.finite_complete hg
    (fun e => ⟨⟨(ha e).1,(ha e).2.1⟩,(ha e).2.2⟩)⟩

/-- The physical dimension is n+2. The four-dimensional threshold is
unchanged in all larger dimensions. -/
theorem odd_higher_of_four {d₀ : ℕ} (h : ∀ d ≥ d₀, Odd d → OddFamily 2 d) :
    ∀ n ≥ 2, ∀ d ≥ d₀, Odd d → OddFamily n d ∧
      CompleteOn Scalar.SigmaTwo (HomogeneousInput n d) (fun i => ODE.LS (Poly.field n i)) := by
  intro n hn d hd ho
  have hh := (h d hd ho).extend ho hn
  exact ⟨hh,hh.complete⟩

end Stability.Isolation
