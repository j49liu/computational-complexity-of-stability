import Stability.Section11.QEVariable
import Stability.Section11.QELogic

/-! Uniform real quantifier elimination on sparse rational sign conditions.
The number of variables, the degrees and the list lengths are unrestricted. -/
noncomputable section
namespace Stability.QE
open Scalar.Numeric PlanarHgas.Sturm

def accept (c : Cases Bool) : DNF := c.flatMap fun z => bif z.2 then [z.1] else []

def project (j : ℕ) (u : DNF) : DNF :=
  u.flatMap fun g => accept (Line.test (specialize j g))

def universal (j : ℕ) (u : DNF) : DNF := opposite (project j (opposite u))

theorem accept_spec {ρ : Env} {c : Cases Bool} {P : Prop}
    (h : Gives ρ c (fun b => b = true ↔ P)) : holds ρ (accept c) ↔ P := by
  rw [accept,holds_flatMap]
  constructor
  · rintro ⟨⟨g,b⟩,hg,hs⟩
    cases b
    · exact (holds_nil ρ hs).elim
    · have he : sat ρ g := by simpa [holds] using hs
      exact (h.2 true ⟨g,hg,he⟩).mp rfl
  intro hp
  obtain ⟨b,g,hg,hs⟩ := h.1
  have he := (h.2 b ⟨g,hg,hs⟩).mpr hp
  subst b
  exact ⟨(g,true),hg,g,List.mem_singleton_self _,hs⟩

theorem holds_project (ρ : Env) (j : ℕ) (u : DNF) :
    holds ρ (project j u) ↔ ∃ x : ℝ, holds (Function.update ρ j x) u := by
  have ha (g : Clause) :
      holds ρ (accept (Line.test (specialize j g))) ↔ ∃ x, sat (Function.update ρ j x) g := by
    simp only [accept_spec (Line.test_spec ρ (specialize j g)),specialize_spec]
  simp only [project,holds_flatMap,ha]
  exact ⟨fun ⟨g,hg,x,h⟩ => ⟨x,g,hg,h⟩,fun ⟨x,g,hg,h⟩ => ⟨g,hg,x,h⟩⟩

theorem holds_universal (ρ : Env) (j : ℕ) (u : DNF) :
    holds ρ (universal j u) ↔ ∀ x : ℝ, holds (Function.update ρ j x) u := by
  simp only [universal,holds_opposite,holds_project,not_exists,not_not]

theorem accept_pr : Primrec accept :=
  Primrec.list_flatMap (g := fun (_ : Cases Bool) (z : Clause × Bool) =>
    bif z.2 then [z.1] else []) .id
    (Primrec.cond (Primrec.snd.comp .snd)
      (Primrec.list_cons.comp (Primrec.fst.comp .snd) (.const [])) (.const [])).to₂

theorem project_pr : Primrec₂ project :=
  Primrec.list_flatMap (g := fun (z : ℕ × DNF) g => accept (Line.test (specialize z.1 g)))
    .snd (accept_pr.comp (Line.test_pr.comp (specialize_pr.comp (Primrec.fst.comp .fst) .snd))).to₂

theorem universal_pr : Primrec₂ universal :=
  (opposite_pr.comp (project_pr.comp .fst (opposite_pr.comp .snd))).to₂

end Stability.QE
