import Stability.AppendixA.TransferBoundary
import Stability.AppendixA.TransferInversion
import Stability.AppendixA.TransferPorts

/-! # Recurrence for the transfer program with external sampling and patching -/
noncomputable section
namespace Stability.Transfer

theorem physical_run {I A H Q : Type} [DecidableEq I] {g : Logical.Graph Q I A H}
    {n : ℕ} {q t : Q} {x y : Media I A H}
    (h : Run (compile g) n (.base q) x (.base t) y) :
    ∃ j ≤ n, Logical.Run g j q (project (contents x)) t (project (contents y)) :=
  reverse_run (Run.splits _) (fun _ _ _ _ h => h.contents) h

end Stability.Transfer

namespace Stability.Unary
open Transfer Logical Counter.Print Rates.Universal
variable {m K : ℕ} {A B C H : Type} {c : Padding.Cost}
    {a : Device m A H} {b : Device m B H} {d : Device m C H}
    {x y : Boundary} {i t : ℕ}

theorem Cycle.logical (h : Cycle a b d x y i) :
    ∃ t ≤ i, Epoch (program a b d) x y t :=
  h.project (Transfer.Run.splits _)

theorem Interpreter.cycle_iff (g : Interpreter a b d K c) :
    (∃ i, Cycle a b d x y i) ↔ ∃ t, Epoch (program a b d) x y t := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨t,_,ht⟩ := h.logical
    exact ⟨t,ht⟩
  rintro ⟨_,h⟩
  obtain ⟨i,_,_,hi⟩ := g.cycle h
  exact ⟨i,hi⟩

/-- No well-formedness is required of the two physical tapes beyond
their projected boundary data. -/
theorem Interpreter.recurrence (g : Interpreter a b d K c) (j n : ℕ) :
    (∃ X : ℕ → Boundary, (X 0).1 = j ∧ (X 0).2.1 = n ∧
      ∀ r, ∃ i, Cycle a b d (X r) (X (r+1)) i) ↔ ¬ U j n := by
  simp only [g.cycle_iff]
  exact g.immortal j n

theorem Interpreter.two_sided (g : Interpreter a b d K c) (j n : ℕ) :
    (∃ X : ℤ → Boundary, ∀ r, (X r).1 = j ∧ (X r).2.1 = n ∧
      ∃ i, 0 < i ∧ i ≤ budget K (Padding.clock c j n) ∧ Cycle a b d (X r) (X (r+1)) i)
      ↔ ¬ U j n := by
  constructor
  · rintro ⟨X,h⟩
    apply (g.recurrence j n).mp
    refine ⟨fun r => X r,by simpa using (h 0).1,by simpa using (h 0).2.1,fun r => ?_⟩
    obtain ⟨_,_,i,_,_,hi⟩ := h r
    exact ⟨i,by simpa using hi⟩
  intro hn
  obtain ⟨X,h⟩ := g.positive j n hn
  refine ⟨X,fun r => ?_⟩
  obtain ⟨he,hn,t,_,ht⟩ := h r
  exact ⟨he,hn,by simpa only [he,hn] using g.cycle ht⟩

end Stability.Unary
