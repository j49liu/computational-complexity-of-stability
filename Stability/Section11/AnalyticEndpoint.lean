import Stability.Section11.PowerIsolated
import Stability.Section11.AverageFlow
import Stability.Section11.LocalStrict

/-! Proposition 11.3. Local asymptotic stability on the nonexpansion
promise with a unique equilibrium, in every physical dimension n + 2. -/
namespace Stability
open Plane Pad Power IndexTest Nonexpansion

theorem Average.isolated_power (n : ℕ) : Average.IsolatedPower n :=
  fun _ hf h0 hp => PowerBound.positive hf h0 hp

theorem Nonexpansion.las_complete (n : ℕ) : CompleteOn REPred (Valid n) (Local n) :=
  Average.complete_of_power (Average.isolated_power n)

theorem StrictTaylor.las_endpoint (n : ℕ) :
    CompleteOn REPred (Holds (StrictTaylor.Entire (n := n)) Admissible)
      (Holds (StrictTaylor.Entire (n := n)) ODE.LAS) := by
  obtain ⟨⟨U,hU,hu⟩,hh⟩ := Nonexpansion.las_complete n
  constructor
  · obtain ⟨f,hf,ht⟩ := StrictTaylor.to_entire n
    refine ⟨U ∘ f,Partrec.comp hU hf.to_comp,?_⟩
    rintro i ⟨F,hF,ha⟩
    have he := ht i F hF
    exact (hu _ ⟨F,he,ha⟩).trans ((Taylor.holds_iff he ODE.LAS).trans (hF.holds ODE.LAS).symm)
  obtain ⟨g,hg,ht⟩ := StrictTaylor.from_entire n
  intro A hA
  obtain ⟨f,hf,hr⟩ := hh A hA
  refine ⟨g ∘ f,hg.to_comp.comp hf,fun e => ?_⟩
  obtain ⟨⟨F,hF,ha⟩,he⟩ := hr e
  have h := ht _ _ hF
  exact ⟨⟨F,h,ha⟩,he.trans ((Taylor.holds_iff hF ODE.LAS).trans (h.holds ODE.LAS).symm)⟩

end Stability

