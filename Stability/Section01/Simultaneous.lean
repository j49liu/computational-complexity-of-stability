import Stability.Section01.Results

/-! # One family of entire programs for both attraction problems

The same index encodes the Gaussian multiple for the local and
global tests, including their additional promises. -/
namespace Stability.StrictTaylor
open Plane Pad Power Scalar Rates IndexTest

theorem simultaneous {K : ℝ} (hK : 1 < K) (n p : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, ∃ F : Space (n+2) → Space (n+2),
      Entire (f e) F ∧ EntirePromise p (Restricted K) F ∧
      (Holds Entire (ODE.LAS (E := Space (n+2))) (f e) ↔ Index.Cofinite e) ∧
      (Holds Entire (ODE.GAS (E := Space (n+2))) (f e) ↔ Index.Total e) := by
  obtain ⟨d,h⟩ := theorem_4_1 hK p
  obtain ⟨g,hg,he⟩ := h n d le_rfl
  obtain ⟨u,hu,ha⟩ := Gaussian.transfer (n+2)
  obtain ⟨v,hv,hb⟩ := from_entire (n+2)
  refine ⟨v ∘ u ∘ g,hv.comp (hu.comp hg),fun e => ?_⟩
  obtain ⟨⟨⟨hd,hr⟩,hz⟩,hl,ht⟩ := he e
  have hc := ha d (g e) hd
  have hw := hb _ _ hc.accepts
  exact ⟨_,hw,⟨hc.nonpoly,Gaussian.global_lipschitz _ _,hc.jet p hz,hc.growth K hr⟩,
    (hw.holds _).trans (hc.las.trans hl),(hw.holds _).trans (hc.gas.trans ht)⟩

end Stability.StrictTaylor
