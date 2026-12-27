import Stability.AppendixA.CounterLoad
import Rates.Universal

/-! # The uniform reduction to one-counter programs -/

namespace Stability.Counter
open Scalar.Machine Encodable Rates.Universal

def instanceCode (j n : ℕ) := encodeInstance (program j) (encode (data j,n))

theorem instanceCode_pr : Primrec₂ instanceCode :=
  encodeInstance_primrec₂.comp (program_primrec.comp .fst)
    (Primrec.encode.comp ((data_primrec.comp .fst).pair .snd))

theorem universal_source :
    ∃ W : ℕ → ℕ → Source, Primrec₂ W ∧ ∀ j n, Stops (W j n) (0,1) ↔ U j n := by
  obtain ⟨w,hw,h⟩ := checker_compiler boundedHalts boundedHalts_primrec₂
  exact ⟨fun j n => w (instanceCode j n),hw.comp instanceCode_pr,
    fun j n => (h _).trans (predicate_iff_exists_bound _).symm⟩

theorem universal_immortal :
    ∃ W : ℕ → ℕ → Source, Primrec₂ W ∧ ∀ j n,
      (∃ u, PortWalk.Infinite (sourceMachine (W j n)).run u) ↔ ¬ U j n := by
  obtain ⟨W,hW,h⟩ := universal_source
  exact ⟨W,hW,fun j n => (source_iff _).trans (not_congr (h j n))⟩

end Stability.Counter
