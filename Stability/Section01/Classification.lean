import Stability.Section03.LSConstruction
import Stability.Section04.AttractionConstruction

/-! The remaining construction obligations and their consequences on
the two input representations. All conclusions below that require a
polynomial reduction have the corresponding hypothesis in their type. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates

variable {n d : ℕ} {K : ℝ}

def PolynomialResult (n d : ℕ) :=
  CompleteOn PiThree (Poly.Domain n d) (fun e => ODE.LS (Poly.field n e)) ∧
  CompleteOn SigmaThree (Poly.Domain n d) (fun e => ODE.LAS (Poly.field n e)) ∧
  CompleteOn PiTwo (Poly.Domain n d) (fun e => ODE.GAS (Poly.field n e))

def TaylorResult (n : ℕ) :=
  CompleteOn PiThree (Domain n) (Taylor.Holds (n := n) ODE.LS) ∧
  CompleteOn SigmaThree (Domain n) (Taylor.Holds (n := n) ODE.LAS) ∧
  CompleteOn PiTwo (Domain n) (Taylor.Holds (n := n) ODE.GAS)

theorem classify (hp : PulseConstruction n d) (ha : AttractionConstruction n d K) :
    PolynomialResult n d ∧ TaylorResult n := by
  obtain ⟨g,hg,h⟩ := ha.family
  have hl : Hard SigmaThree (Poly.Domain n d) (fun e => ODE.LAS (Poly.field n e)) :=
    hard_of_complete_index Index.cofinite_complete hg (fun e => ⟨(h e).1,(h e).2.2.1⟩)
  have hh : Hard PiTwo (Poly.Domain n d) (fun e => ODE.GAS (Poly.field n e)) :=
    hard_of_complete_index Index.total_complete hg (fun e => ⟨(h e).1,(h e).2.2.2⟩)
  exact ⟨⟨hp.ls,⟨(Poly.upper n d).2.1,hl⟩,⟨(Poly.upper n d).2.2,hh⟩⟩,
    ⟨⟨(Taylor.upper n).1,Taylor.of_polynomial hp.ls.2⟩,
      ⟨(Taylor.upper n).2.1,Taylor.of_polynomial hl⟩,Taylor.gas_complete n⟩⟩

end Stability
