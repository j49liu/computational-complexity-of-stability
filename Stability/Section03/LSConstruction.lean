import Stability.Section03.Pulses

noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates

/-- In physical dimension four there are two additional coordinates
after the first pair. The LS and attraction families can differ. -/
def PulseConstruction (n d : ℕ) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
    ∃ f X, ODE.Realizes f (Poly.field n (g e)) ∧ Pulses.Estimates e f X

variable {n d : ℕ}

theorem PulseConstruction.ls (h : PulseConstruction n d) :
    CompleteOn PiThree (Poly.Domain n d) (fun e => ODE.LS (Poly.field n e)) := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨(Poly.upper n d).1,Pulses.polynomial_hard hg (fun i => (h i).1) (fun i => (h i).2)⟩

end Stability
