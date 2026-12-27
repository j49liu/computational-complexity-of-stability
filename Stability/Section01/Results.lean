import Stability.Section01.FromDrawings
import Stability.Section07.ChartCircuit

/-! # Theorems 1.1 and 4.1 and Corollary 11.1

The index n+2 represents physical dimension n+4. Choose the degree
threshold before n. For attraction the two reductions use the same
primitive recursive map on polynomial lists. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates PowerPadding Radial Radial.Lift

variable {K : ℝ}

theorem theorem_1_1 (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      StrictTaylor.Conclusions (n+2) p K ∧
      ∀ d ≥ d₀, PolynomialResult (n+2) d ∧ StrongPolynomial (n+2) d p K :=
  from_drawing hK (Chart.interpreter hK) p

theorem theorem_4_1 (hK : 1 < K) (p : ℕ) :
    ∃ d₀, ∀ n : ℕ, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Primrec g ∧ ∀ e,
      AttractionInput (n+2) d p K (g e) ∧
      (ODE.LAS (Poly.field (n+2) (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field (n+2) (g e)) ↔ Index.Total e) := by
  obtain ⟨d₀,H⟩ := four_from_sections (Chart.geometry hK) p
  refine ⟨max d₀ (2*p+4),fun n d hd => ?_⟩
  induction n with
  | zero => exact H d (by omega)
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hm : Odd (2*p+3) := ⟨p+1,by omega⟩
    refine ⟨PowerPadding.index (n+2) (2*p+3) ∘ g,(index_pr _ _).comp hg,fun e =>
      ⟨valid_attraction hm (by omega) (by omega) (by omega) hK.le (he e).1,
        (PowerPadding.tests hm _ _).2.1.trans (he e).2.1,
        (PowerPadding.tests hm _ _).2.2.trans (he e).2.2⟩⟩

theorem corollary_11_1 (hK : 1 < K) (n p : ℕ) :
    StrictTaylor.Conclusions (n+2) p K := by
  obtain ⟨_,h⟩ := theorem_1_1 hK p
  exact (h n).2.2.2.1

/- Theorem 7.3 has one threshold for both parities and every
physical dimension at least four. -/
namespace Homogeneous

theorem classification_four :
    ∃ d₀ ≥ 3, ∀ n ≥ 2, ∀ d ≥ d₀,
      (AnnularReduction n d ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i))) ∧
      (Odd d → EscapeReduction n d HaltsZero ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.LAS (Poly.field n i)) ∧
      CompleteOn REPred (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
        (fun i => ODE.GAS (Poly.field n i))) :=
  from_drawings Chart.countdown (Chart.interpreter (K := 2) (by norm_num))

end Homogeneous
end Stability

