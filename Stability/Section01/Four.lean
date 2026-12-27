import Stability.Section01.Classification
import Stability.Section11.NonexpansionGAS

/-! ## Theorem 1.1 and the first row of Table 1

Space n has n+2 real coordinates. The original polynomial programs are
finite lists. Removing the fixed-degree promise does not require a degree
recognizer. Reductions here take construction hypotheses explicitly.
The upper bounds and the analytic GAS result do not. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates

def Poly.All (n e : ℕ) := Poly.field n e 0 = 0

def ListResult (n : ℕ) :=
  CompleteOn PiThree (Poly.All n) (fun e => ODE.LS (Poly.field n e)) ∧
  CompleteOn SigmaThree (Poly.All n) (fun e => ODE.LAS (Poly.field n e)) ∧
  CompleteOn PiTwo (Poly.All n) (fun e => ODE.GAS (Poly.field n e))

theorem Poly.all_upper (n : ℕ) :
    Upper PiThree (Poly.All n) (fun e => ODE.LS (Poly.field n e)) ∧
    Upper SigmaThree (Poly.All n) (fun e => ODE.LAS (Poly.field n e)) ∧
    Upper PiTwo (Poly.All n) (fun e => ODE.GAS (Poly.field n e)) :=
  Power.upper (p := Poly.program n) (fun e _ => ⟨_,Poly.name n e⟩) (fun _ h => h)

theorem CompleteOn.enlarge {C : (ℕ → Prop) → Prop} {A B P : ℕ → Prop}
    (h : CompleteOn C A P) (hle : ∀ e, A e → B e) (hu : Upper C B P) :
    CompleteOn C B P := by
  refine ⟨hu,fun Q hQ => ?_⟩
  obtain ⟨f,hf,hp⟩ := h.2 Q hQ
  exact ⟨f,hf,fun e => ⟨hle _ (hp e).1,(hp e).2⟩⟩

theorem PolynomialResult.lists {n d : ℕ} (h : PolynomialResult n d) :
    ListResult n := by
  have he : ∀ e, Poly.Domain n d e → Poly.All n e := fun _ h => h.1
  exact ⟨h.1.enlarge he (Poly.all_upper n).1,
    h.2.1.enlarge he (Poly.all_upper n).2.1,h.2.2.enlarge he (Poly.all_upper n).2.2⟩

/-- The program promise includes the derivative, the unique equilibrium
and the global growth inequality for exactly the same Euclidean radius. -/
def Taylor.RestrictedDomain (n : ℕ) (K : ℝ) (i : ℕ) :=
  ∃ F, Accepts (n := n) i F ∧ Restricted K F

theorem AttractionConstruction.taylor_promised {n d : ℕ} {K : ℝ}
    (h : AttractionConstruction n d K) :
    CompleteOn SigmaThree (Taylor.RestrictedDomain n K) (Taylor.Holds (n := n) ODE.LAS) ∧
    CompleteOn PiTwo (Taylor.RestrictedDomain n K) (Taylor.Holds (n := n) ODE.GAS) := by
  obtain ⟨g,hg,hp⟩ := h.family
  obtain ⟨f,hf,ha⟩ := Poly.compile n
  have valid (e : ℕ) := ha (g e) (hp e).1.1
  have hd (e : ℕ) : Taylor.RestrictedDomain n K ((f ∘ g) e) :=
    ⟨_,valid _,(hp _).2.1⟩
  have upper {C P} (hu : Upper C (Domain n) P) :
      Upper C (Taylor.RestrictedDomain n K) P := by
    obtain ⟨Q,hQ,hQ'⟩ := hu
    refine ⟨Q,hQ,fun i hi => ?_⟩
    obtain ⟨F,hF,_⟩ := hi
    exact hQ' i ⟨F,hF⟩
  have reduce {C A P} (hc : Index.Complete C A)
      (he : ∀ e, P (Poly.field n (g e)) ↔ A e) :
      Hard C (Taylor.RestrictedDomain n K) (Taylor.Holds P) := by
    intro Q hQ
    obtain ⟨u,hu,hu'⟩ := hc.2 Q hQ
    exact ⟨(f ∘ g) ∘ u,(hf.to_comp.comp hg).comp hu,fun e =>
      ⟨hd _,(hu' e).trans ((he _).symm.trans (Taylor.holds_iff (valid _) _).symm)⟩⟩
  exact ⟨⟨upper (Taylor.upper n).2.1,reduce Index.cofinite_complete (fun e => (hp e).2.2.1)⟩,
    ⟨upper (Taylor.upper n).2.2,reduce Index.total_complete (fun e => (hp e).2.2.2)⟩⟩

theorem Taylor.gas_nonexpanding (n : ℕ) :
    CompleteOn PiTwo (Nonexpansion.Valid n) (Taylor.Holds (n := n) ODE.GAS) := by
  obtain ⟨P,hP,h⟩ := (Taylor.upper n).2.2
  have hu : Upper PiTwo (Nonexpansion.Valid n) (Taylor.Holds (n := n) ODE.GAS) := by
    refine ⟨P,hP,fun e he => ?_⟩
    obtain ⟨F,hF,_⟩ := he
    exact h e ⟨F,hF⟩
  have hl : CompleteOn PiTwo (Nonexpansion.LinearDomain n) (Taylor.Holds (n := n) ODE.GAS) :=
    Nonexpansion.gas_complete n
  exact hl.enlarge (fun _ ⟨_,ha,hb,_⟩ => ⟨_,ha,hb⟩) hu

/-- Physical dimension n+4. A common threshold follows once the two
polynomial realizations are supplied in every required dimension. -/
theorem from_four {K : ℝ}
    (hls : ∃ d₁, ∀ n d : ℕ, d₁ ≤ d → PulseConstruction (n+2) d)
    (ha : ∃ d₂, ∀ n d : ℕ, d₂ ≤ d → AttractionConstruction (n+2) d K) :
    ∃ d₀, ∀ n : ℕ, ListResult (n+2) ∧ TaylorResult (n+2) ∧
      ∀ d : ℕ, d₀ ≤ d → PolynomialResult (n+2) d := by
  obtain ⟨a,h₁⟩ := hls
  obtain ⟨b,h₂⟩ := ha
  have h (n d : ℕ) (hd : max a b ≤ d) :=
    classify (h₁ n d (max_le_iff.mp hd).1) (h₂ n d (max_le_iff.mp hd).2)
  refine ⟨max a b,fun n => ?_⟩
  obtain ⟨hp,ht⟩ := h n _ le_rfl
  exact ⟨hp.lists,ht,fun d hd => (h n d hd).1⟩

end Stability
