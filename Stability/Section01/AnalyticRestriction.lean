import Stability.Section01.Analytic
import Stability.Section01.Main

/-! # Restricting the analytic classifications in Theorem 1.1

For local inputs the restriction is on the germ of the field. On an
entire input analytic continuation identifies it with the restriction
on the global field. Both code translations preserve the germ. -/
namespace Stability
open Plane Pad Power Scalar Rates Nonexpansion
variable {C : (ℕ → Prop) → Prop} {n : ℕ} {P : (Space n → Space n) → Prop}

def NonpolyGerm (F : Space n → Space n) := ¬ LocalTaylor.PolynomialGerm F
def NonpolyField (F : Space n → Space n) := ¬ PolynomialField F

theorem restricted_local
    (h : Hard C (Nonpoly n) (Taylor.Holds P))
    (hu : Upper C (IndexTest.Domain (StrictTaylor.Accepts (n := n)))
      (IndexTest.Holds StrictTaylor.Accepts P))
    (he : ∀ {i F}, StrictTaylor.Accepts i F → (IndexTest.Holds StrictTaylor.Accepts P i ↔ P F)) :
    CompleteOn C (IndexTest.Holds StrictTaylor.Accepts (NonpolyGerm (n := n)))
      (IndexTest.Holds StrictTaylor.Accepts P) := by
  obtain ⟨Q,hQ,hq⟩ := hu
  refine ⟨⟨Q,hQ,fun i ⟨F,hF,_⟩ => hq i ⟨F,hF⟩⟩,?_⟩
  obtain ⟨f,hf,ht⟩ := LocalTaylor.of_entire n
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.from_local n
  intro A hA
  obtain ⟨u,hu,hr⟩ := h A hA
  refine ⟨g ∘ f ∘ u,hg.to_comp.comp (hf.to_comp.comp hu),fun e => ?_⟩
  obtain ⟨⟨F,hF,hp⟩,ha⟩ := hr e
  have hl := hg' _ _ (ht _ _ hF)
  exact ⟨⟨F,hl,(LocalTaylor.polynomial_germ_iff hF).not.mpr hp⟩,
    ha.trans ((Taylor.holds_iff hF P).trans (he hl).symm)⟩

def StrictNonpoly (n : ℕ) :=
  StrictTaylor.Both StrictTaylor.Entire PiThree (ODE.LS (E := Space n)) NonpolyField ∧
  StrictTaylor.Both StrictTaylor.Entire SigmaThree (ODE.LAS (E := Space n)) NonpolyField ∧
  StrictTaylor.Both StrictTaylor.Entire PiTwo (ODE.GAS (E := Space n)) NonpolyField ∧
  CompleteOn PiThree (IndexTest.Holds (StrictTaylor.Accepts (n := n)) NonpolyGerm)
    (IndexTest.Holds (StrictTaylor.Accepts (n := n)) ODE.LS) ∧
  CompleteOn SigmaThree (IndexTest.Holds (StrictTaylor.Accepts (n := n)) NonpolyGerm)
    (IndexTest.Holds (StrictTaylor.Accepts (n := n)) ODE.LAS)

theorem NonpolyResult.strict (h : NonpolyResult n) : StrictNonpoly n :=
  ⟨Slit.strict_entire (StrictTaylor.entire_upper n).1 h.1.2,
    Slit.strict_entire (StrictTaylor.entire_upper n).2.1 h.2.1.2,
    Slit.strict_entire (StrictTaylor.entire_upper n).2.2 h.2.2.2,
    restricted_local h.1.2 (StrictTaylor.local_upper n).1 StrictTaylor.Accepts.ls,
    restricted_local h.2.1.2 (StrictTaylor.local_upper n).2 StrictTaylor.Accepts.las⟩

/-- Proposition 11.4 on strict componentwise names. The reduction
already has an asymptotically stable linearization on both answers. -/
theorem StrictTaylor.gas_endpoint (n : ℕ) :
    StrictTaylor.Both StrictTaylor.Entire PiTwo (ODE.GAS (E := Space n))
      (fun F => Admissible F ∧ StableLinearization F) ∧
    StrictTaylor.Both StrictTaylor.Entire PiTwo (ODE.GAS (E := Space n)) Admissible :=
  ⟨Slit.strict_entire (StrictTaylor.entire_upper n).2.2 (Nonexpansion.gas_complete n).2,
    Slit.strict_entire (StrictTaylor.entire_upper n).2.2 (Taylor.gas_nonexpanding n).2⟩

/-- The two independent classifications already available in dimension four. -/
theorem analytic_four :
    StrictTaylor.Both StrictTaylor.Entire PiThree (ODE.LS (E := Space 2)) NonpolyField ∧
    CompleteOn PiThree (IndexTest.Holds (StrictTaylor.Accepts (n := 2)) NonpolyGerm)
      (IndexTest.Holds (StrictTaylor.Accepts (n := 2)) ODE.LS) ∧
    StrictTaylor.Both StrictTaylor.Entire PiTwo (ODE.GAS (E := Space 2)) NonpolyField := by
  obtain ⟨_,h⟩ := lyapunov_stability 0
  have hh := (h 0).nonpoly.2
  exact ⟨Slit.strict_entire (StrictTaylor.entire_upper 2).1 hh,
    restricted_local hh (StrictTaylor.local_upper 2).1 StrictTaylor.Accepts.ls,
    Slit.strict_entire (StrictTaylor.entire_upper 2).2.2 (nonpoly_gas_complete 2).2⟩

end Stability
