import Stability.Section01.Results
import Stability.Section12.LocalCertificates

/-! # Certificate obstructions in every dimension at least four

The degree threshold is independent of the dimension. For attraction,
a single reduction makes LAS and GAS agree on its image while keeping
the zero jet and the prescribed growth bound. This gives a globally
attracting counterexample to every sound search for LAS certificates. -/
namespace Stability.Certificates
open Plane Pad Power Scalar Rates Rates.Separation PowerPadding

variable {K : ℝ}

/-- In physical dimension `n+4`, every uniformly semidecidable sound
search for any of the three tests misses a positive instance. -/
theorem polynomial_all :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀,
      Incomplete (Poly.Domain (n+2) d) (fun i => ODE.LS (Poly.field (n+2) i)) ∧
      Incomplete (Poly.Domain (n+2) d) (fun i => ODE.LAS (Poly.field (n+2) i)) ∧
      Incomplete (Poly.Domain (n+2) d) (fun i => ODE.GAS (Poly.field (n+2) i)) := by
  obtain ⟨d₀,h⟩ := theorem_1_1 (by norm_num : (1:ℝ) < 2) 0
  exact ⟨d₀,fun n d hd => polynomial (((h n).2.2.2.2 d hd).1)⟩

/-- The obstructions hold for both answers on the respective promise
classes of Theorems 3.1 and 4.1. -/
theorem polynomial_promises (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀,
      (Incomplete (LocalInput (n+2) d p) (fun i => ODE.LS (Poly.field (n+2) i)) ∧
       Incomplete (LocalInput (n+2) d p) (fun i => ¬ODE.LS (Poly.field (n+2) i))) ∧
      (Incomplete (AttractionInput (n+2) d p K) (fun i => ODE.LAS (Poly.field (n+2) i)) ∧
       Incomplete (AttractionInput (n+2) d p K) (fun i => ¬ODE.LAS (Poly.field (n+2) i))) ∧
      (Incomplete (AttractionInput (n+2) d p K) (fun i => ODE.GAS (Poly.field (n+2) i)) ∧
       Incomplete (AttractionInput (n+2) d p K) (fun i => ¬ODE.GAS (Poly.field (n+2) i))) := by
  obtain ⟨d₀,h⟩ := theorem_1_1 hK p
  refine ⟨d₀,fun n d hd => ?_⟩
  obtain ⟨hl,ha,hg⟩ := ((h n).2.2.2.2 d hd).2
  exact ⟨both (fun Q hQ => hl.2 Q (piTwo_piThree hQ)),
    both (fun Q hQ => ha.2 Q (piTwo_sigmaThree hQ)),both hg.2⟩

/-- The restriction to inputs on which LAS and GAS coincide is already
Π⁰₂-hard. The reduction enumerates the downward closure of a c.e. set. -/
theorem coincident_attraction (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀, Hard PiTwo
      (fun i => AttractionInput (n+2) d p K i ∧
        (ODE.LAS (Poly.field (n+2) i) ↔ ODE.GAS (Poly.field (n+2) i)))
      (fun i => ODE.GAS (Poly.field (n+2) i)) := by
  obtain ⟨d₀,h⟩ := theorem_4_1 hK p
  obtain ⟨f,hf,ha⟩ := downward
  refine ⟨d₀,fun n d hd => ?_⟩
  obtain ⟨g,hg,he⟩ := h n d hd
  refine hard_of_complete_index Index.infinite_complete (hg.comp hf).to_comp (fun e => ?_)
  obtain ⟨hv,hl,ht⟩ := he (f e)
  have hh := ht.trans (ha e).1
  exact ⟨⟨hv,(hl.trans (ha e).2).trans hh.symm⟩,hh⟩

/-- Corollary 12.1. No existential-universal predicate sound for local attraction on
the promised inputs can cover all globally attracting inputs. -/
theorem polynomial_no_separator (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀, ∀ Q : ℕ → Prop, SigmaTwo Q →
      (∀ i, AttractionInput (n+2) d p K i → Q i → ODE.LAS (Poly.field (n+2) i)) →
      ∃ i, AttractionInput (n+2) d p K i ∧ ODE.GAS (Poly.field (n+2) i) ∧ ¬Q i := by
  obtain ⟨d₀,h⟩ := coincident_attraction hK p
  refine ⟨d₀,fun n d hd Q hq hs => ?_⟩
  by_contra! hall
  exact hard (h n d hd) ⟨Q,hq,fun i hi =>
    ⟨fun h' => hi.2.mp (hs i hi.1 h'),hall i hi.1⟩⟩

/-- Corollary 12.1. Even a search required to certify only LAS misses some GAS input.
The witness has exact degree d and vanishing jet through order p. -/
theorem polynomial_local_misses_global (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀, ∀ V : ℕ → ℕ → Prop,
      REPred (fun z : ℕ × ℕ => V z.1 z.2) →
      (∀ i k, AttractionInput (n+2) d p K i → V i k → ODE.LAS (Poly.field (n+2) i)) →
      ∃ i, AttractionInput (n+2) d p K i ∧ ODE.GAS (Poly.field (n+2) i) ∧ ∀ k, ¬V i k := by
  obtain ⟨d₀,h⟩ := polynomial_no_separator hK p
  refine ⟨d₀,fun n d hd V hv hs => ?_⟩
  obtain ⟨i,hi,hg,hn⟩ := h n d hd _ (re_sigmaTwo (Index.project_enumerable (P := V) hv))
    (fun i hi ⟨k,hk⟩ => hs i k hi hk)
  exact ⟨i,hi,hg,not_exists.mp hn⟩

end Stability.Certificates
