import Stability.Section11.Nonpolynomial
import Rates.Separation

/-! ## Which promises admit finite certificates?

At a valid input, a sound positive certificate implies the property.
A certificate number can stand for a template or a degree. It need not
encode the real coefficients if their existence is semidecidable.
The verifier may behave arbitrarily outside the promise. -/
namespace Stability.Certificates
open Plane Scalar Rates Rates.Separation Pad Power
variable {D P : ℕ → Prop}

/-- One uniform semidecision procedure for all candidate numbers. -/
def Incomplete (D P : ℕ → Prop) :=
  ∀ V : ℕ → ℕ → Prop, REPred (fun z : ℕ × ℕ => V z.1 z.2) →
    (∀ e k, D e → V e k → P e) → ∃ e, D e ∧ P e ∧ ∀ k, ¬ V e k

theorem missed (h : ¬ Upper SigmaTwo D P) : Incomplete D P := by
  intro V hv hs
  by_contra! hall
  refine h ⟨_,re_sigmaTwo (Index.project_enumerable (P := V) hv),fun e he => ?_⟩
  exact ⟨fun ⟨k,hk⟩ => hs e k he hk,hall e he⟩

theorem hard (h : Hard PiTwo D P) : ¬ Upper SigmaTwo D P := by
  obtain ⟨f,hf,he⟩ := h _ Index.total_complete.1
  rintro ⟨Q,hQ,hp⟩
  exact Index.total_not_sigma (sigmaTwo_comp hQ hf
    (fun e => (he e).2.trans (hp _ (he e).1).symm))

theorem both (h : Hard PiTwo D P) :
    Incomplete D P ∧ Incomplete D (fun e => ¬ P e) := by
  refine ⟨missed (hard h),?_⟩
  intro V hv hs
  by_contra! hall
  let Q := fun e => ∃ k, V e k
  have hQ : REPred Q := Index.project_enumerable (P := V) hv
  refine hard h ⟨fun e => ¬ Q e,⟨fun e _ => Q e,Partrec.comp hQ Computable.fst,
    fun e => by simp⟩,fun e he => ?_⟩
  exact ⟨fun hn => by_contra (fun hp => hn (hall e he hp)),
    fun hp ⟨k,hk⟩ => hs e k he hk hp⟩

/-- No single semidecidable family can cover all positive instances of
any of the three tests under the stated hardness assumptions. -/
theorem three {L A G : ℕ → Prop} (hl : Hard PiThree D L) (ha : Hard SigmaThree D A)
    (hg : Hard PiTwo D G) : Incomplete D L ∧ Incomplete D A ∧ Incomplete D G :=
  ⟨missed (hard fun Q hQ => hl Q (piTwo_piThree hQ)),
    missed (hard fun Q hQ => ha Q (piTwo_sigmaThree hQ)),missed (hard hg)⟩

theorem polynomial {n d : ℕ} (h : PolynomialResult n d) :
    Incomplete (Poly.Domain n d) (fun e => ODE.LS (Poly.field n e)) ∧
    Incomplete (Poly.Domain n d) (fun e => ODE.LAS (Poly.field n e)) ∧
    Incomplete (Poly.Domain n d) (fun e => ODE.GAS (Poly.field n e)) :=
  three h.1.2 h.2.1.2 h.2.2.2

/-- The conclusion is unconditional on the endpoint family. -/
theorem gas (n : ℕ) :
    Incomplete (Nonexpansion.LinearDomain n) (Stable n) ∧
    Incomplete (Nonexpansion.LinearDomain n) (fun e => ¬ Stable n e) :=
  both (Nonexpansion.gas_complete n).2

theorem nonpoly (n : ℕ) :
    Incomplete (Nonexpansion.Nonpoly n) (Stable n) :=
  (both (Nonexpansion.nonpoly_gas_complete n).2).1

end Stability.Certificates
