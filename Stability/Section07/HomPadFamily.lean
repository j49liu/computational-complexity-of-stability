import Stability.Section07.HomPadCode
import Stability.Section04.AttractionConstruction

/-! # Dimension transfer for the annular reduction

The four-dimensional source has list index 2. A degree threshold valid
for that source works unchanged in every larger dimension. -/
namespace Stability.Homogeneous
open Plane

def AnnularReduction (n d : ℕ) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
    Homogeneous d (Poly.field n (g e)) ∧ NonisolatedZero (Poly.field n (g e)) ∧
    CompleteAnnuli (Poly.field n (g e)) ∧
    (ODE.LS (Poly.field n (g e)) ↔ Index.FiniteSection e)

variable {n m d : ℕ}

theorem AnnularReduction.pad (h : AnnularReduction n d) (hle : n ≤ m) (hd : 0 < d) :
    AnnularReduction m d := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨f,hf,h⟩ := Homogeneous.pad hle hd
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨hv,hh,hz,ha,hs⟩ := he e
  obtain ⟨hv',hh',hs',ha',hz'⟩ := h _ hv hh
  exact ⟨hv',hh',hz' (.inr hz),ha' ha,hs'.trans hs⟩

theorem AnnularReduction.complete (h : AnnularReduction n d) :
    CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i))
      (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨Poly.homogeneous_upper n d,hard_of_complete_index Index.finite_complete hg ?_⟩
  intro e
  obtain ⟨hv,hh,_,_,hs⟩ := he e
  exact ⟨⟨hv,hh⟩,hs⟩

theorem AnnularReduction.restricted (h : AnnularReduction n d) :
    CompleteOn Scalar.SigmaTwo
      (fun i => Poly.Domain n d i ∧ Homogeneous d (Poly.field n i) ∧
        NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
      (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨A,hA,hc⟩ := Poly.homogeneous_upper n d
  refine ⟨⟨A,hA,fun i hi => hc i ⟨hi.1,hi.2.1⟩⟩,
    hard_of_complete_index Index.finite_complete hg ?_⟩
  intro e
  obtain ⟨hv,hh,hz,ha,hs⟩ := he e
  exact ⟨⟨hv,hh,hz,ha⟩,hs⟩

theorem AnnularReduction.above_four {d₀ : ℕ} (hp : 0 < d₀)
    (h : ∀ d ≥ d₀, AnnularReduction 2 d) :
    ∀ n ≥ 2, ∀ d ≥ d₀, AnnularReduction n d := by
  intro n hn d hd
  exact (h d hd).pad hn (hp.trans_le hd)

/-- The even case uses the preceding odd degree. The increase of the
threshold by one is independent of the number of stationary coordinates. -/
theorem AnnularReduction.adjacent {d₀ : ℕ}
    (h : ∀ d ≥ d₀, Odd d → AnnularReduction 2 d ∧ AnnularReduction 2 (d+1)) :
    ∀ n ≥ 2, ∀ d ≥ d₀+1, AnnularReduction n d := by
  apply AnnularReduction.above_four (Nat.succ_pos _)
  intro d hd
  rcases Nat.even_or_odd d with he|ho
  · obtain ⟨k,hk⟩ := he
    have eq : d = (2*(k-1)+1)+1 := by omega
    rw [eq]
    exact (h _ (by omega : d₀ ≤ 2*(k-1)+1) ⟨k-1,rfl⟩).2
  exact (h d (by omega) ho).1

end Stability.Homogeneous
