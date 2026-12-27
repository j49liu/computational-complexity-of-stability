import Stability.AppendixA.CounterBooksPR
import Stability.AppendixA.CounterCodesPR
import Stability.AppendixA.CounterDecode
import Stability.AppendixA.CounterUniversal

/-! # Lemma A.1. Uniform compilation to a finite binary transition table

The compiler emits a finite list of rows. The row reader uses finite
ordinals for states and Boolean tapes indexed by the integers.
The halting equivalence quantifies over every initial configuration.
-/
namespace Stability.Counter.Print
open PortWalk Rates.Universal

theorem rows_pr : Primrec rows := pages_pr.comp controls_pr rules_pr

theorem rows_pos (p : Source) : 0 < (rows p).length := by
  obtain ⟨f,_,_,hf⟩ := rows_print p
  have h := (hf _).mpr ⟨Binary.boundary (binary (compile p)) (.fail,false),rfl⟩
  exact List.length_pos_of_mem h

theorem compiled_iff (p : Source) :
    (∃ x, Infinite (decode (rows p)).run x) ↔ ¬Stops p (0,1) :=
  (rows_print p).infinite_iff.trans (source_iff p)

theorem compiler_for (r : ℕ → ℕ → Bool) (hr : Primrec₂ r) :
    ∃ C : ℕ → List Row, Primrec C ∧ ∀ n, 0 < (C n).length ∧
      ((∃ x, Infinite (decode (C n)).run x) ↔ ¬∃ k, r n k = true) := by
  obtain ⟨w,hw,h⟩ := checker_compiler r hr
  exact ⟨fun n => rows (w n),rows_pr.comp hw,
    fun n => ⟨rows_pos _,(compiled_iff _).trans (not_congr (h n))⟩⟩

/-- The same primitive recursive list printer gives both the forward
immortality reduction and the two-sided port walk reduction. -/
theorem uniform_compiler :
    ∃ C : ℕ → ℕ → List Row, Primrec₂ C ∧ ∀ j n, 0 < (C j n).length ∧
      ((∃ x, Infinite (decode (C j n)).run x) ↔ ¬U j n) ∧
      ((∃ p, TwoSided (decode (C j n)).ports.step p) ↔ ¬U j n) := by
  obtain ⟨w,hw,h⟩ := universal_source
  refine ⟨fun j n => rows (w j n),rows_pr.comp hw,fun j n => ⟨rows_pos _,?_,?_⟩⟩
  · exact (compiled_iff _).trans (not_congr (h j n))
  exact (decode _).immortal_iff_twoSided.symm.trans ((compiled_iff _).trans (not_congr (h j n)))

/-- The transition-table statement of Lemma A.1. -/
theorem immortality_compiler :
    ∃ C : ℕ → ℕ → List Row, Primrec₂ C ∧
    ∀ j n, (∃ x, Infinite (decode (C j n)).run x) ↔ ¬U j n := by
  obtain ⟨C,hC,h⟩ := uniform_compiler
  exact ⟨C,hC,fun j n => (h j n).2.1⟩

end Stability.Counter.Print
