import Stability.Section11.ExpChange
import Stability.Section11.ExpProgram
import Stability.Section11.Nonzero

/-! ## Theorem 1.1, including the nonpolynomial restriction

The change of speed and all reductions between representations are
proved here. The obligations for the two polynomial families are
explicit arguments of main_of_constructions. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates Nonexpansion

variable {n d : ℕ}

theorem Taylor.nonpoly_of_polynomial {C : (ℕ → Prop) → Prop}
    {P : (Space n → Space n) → Prop}
    (hu : Upper C (Domain n) (Taylor.Holds P))
    (hp : Hard C (Poly.Domain n d) (fun e => P (Poly.field n e)))
    (he : ∀ F : Space n → Space n, ContDiff ℝ 1 F → F 0 = 0 →
      (P (ExpList.transform F) ↔ P F)) :
    CompleteOn C (Nonpoly n) (Taylor.Holds P) := by
  obtain ⟨U,hU,h⟩ := hu
  refine ⟨⟨U,hU,fun e hdom => ?_⟩,fun Q hQ => ?_⟩
  · obtain ⟨F,hF,_⟩ := hdom
    exact h e ⟨F,hF⟩
  obtain ⟨g,hg,hr⟩ := hp Q hQ
  obtain ⟨f,hf,ha⟩ := ExpList.compile n
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨hd,heq⟩ := hr e
  have ht := ha _ hd.1
  have hs := (Endpoint.Code.realization (Poly.decode n (g e))).smooth
  refine ⟨⟨_,ht,ExpList.not_poly (Damping.coordinates _) (Poly.nonzero hd)⟩,?_⟩
  exact heq.trans ((he _ hs hd.1).symm.trans (Taylor.holds_iff ht P).symm)

def NonpolyResult (n : ℕ) :=
  CompleteOn PiThree (Nonpoly n) (Taylor.Holds (n := n) ODE.LS) ∧
  CompleteOn SigmaThree (Nonpoly n) (Taylor.Holds (n := n) ODE.LAS) ∧
  CompleteOn PiTwo (Nonpoly n) (Taylor.Holds (n := n) ODE.GAS)

theorem PolynomialResult.nonpoly (h : PolynomialResult n d) : NonpolyResult n :=
  ⟨Taylor.nonpoly_of_polynomial (Taylor.upper n).1 h.1.2
    (fun _ hf hz => (ExpList.stability hf hz).1),
    Taylor.nonpoly_of_polynomial (Taylor.upper n).2.1 h.2.1.2
      (fun _ hf hz => (ExpList.stability hf hz).2.1),
    nonpoly_gas_complete n⟩

/-- Physical dimension is n+4. The threshold is chosen before n. -/
theorem main_of_constructions {K : ℝ}
    (hls : ∃ d₁, ∀ n d : ℕ, d₁ ≤ d → PulseConstruction (n+2) d)
    (ha : ∃ d₂, ∀ n d : ℕ, d₂ ≤ d → AttractionConstruction (n+2) d K) :
    ∃ d₀, ∀ n : ℕ,
      ListResult (n+2) ∧ TaylorResult (n+2) ∧ NonpolyResult (n+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (n+2) d := by
  obtain ⟨d₀,h⟩ := from_four hls ha
  refine ⟨d₀,fun n => ?_⟩
  obtain ⟨hl,ht,hp⟩ := h n
  exact ⟨hl,ht,(hp d₀ le_rfl).nonpoly,hp⟩

end Stability
