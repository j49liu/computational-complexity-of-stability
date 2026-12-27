import Stability.Section02.Tests
import Stability.Section07.Attraction

noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates

variable {n d : ℕ}

def radius (x : Space n) := Real.sqrt (∑ i, ((sep n).symm x i) ^ 2)

/-- The growth restriction uses the Euclidean radius, including when
K is arbitrarily close to one. -/
def Restricted (K : ℝ) (F : Space n → Space n) :=
  (∀ x, F x = 0 ↔ x = 0) ∧ HasFDerivAt (𝕜 := ℝ) F 0 0 ∧
  ∀ x, (∃ γ, ODE.Solves F x γ) ∧
    ∀ γ, ODE.Solves F x γ → ∀ t, 0 ≤ t → radius (γ t) ≤ K * radius x

def AttractionConstruction (n d : ℕ) (K : ℝ) :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
    (∀ x, Poly.field n (g e) x = 0 ↔ x = 0) ∧ HasFDerivAt (𝕜 := ℝ) (Poly.field n (g e)) 0 0 ∧
    ∃ (S : Radial.Scales) (M : ∀ i, Radial.Machine e i),
      Radial.Model (Poly.field n (g e)) radius K S M

theorem hard_of_complete_index {C : (ℕ → Prop) → Prop} {A D P : ℕ → Prop} {g : ℕ → ℕ}
    (ha : Index.Complete C A) (hg : Computable g)
    (h : ∀ e, D (g e) ∧ (P (g e) ↔ A e)) : Hard C D P := by
  intro Q hQ
  obtain ⟨f,hf,ht⟩ := ha.2 Q hQ
  exact ⟨g ∘ f,hg.comp hf,fun e => ⟨(h _).1,(ht e).trans (h _).2.symm⟩⟩

variable {K : ℝ}

theorem AttractionConstruction.family (h : AttractionConstruction n d K) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
      Restricted K (Poly.field n (g e)) ∧
      (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
      (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e) := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g,hg,fun e => ?_⟩
  obtain ⟨hd,hz,hl,S,M,hm⟩ := h e
  refine ⟨hd,⟨hz,hl,fun x => ⟨hm.exists_sol x,fun γ hγ t ht => ?_⟩⟩,hm.las,hm.gas⟩
  simpa only [hγ.1] using hm.growth hγ le_rfl ht

def Promised (n d : ℕ) (K : ℝ) (e : ℕ) :=
  Poly.Domain n d e ∧ Restricted K (Poly.field n e)

private theorem restrict_upper {C : (ℕ → Prop) → Prop} {D P : ℕ → Prop}
    (h : Upper C D P) (R : ℕ → Prop) : Upper C (fun e => D e ∧ R e) P := by
  obtain ⟨Q,hQ,h⟩ := h
  exact ⟨Q,hQ,fun e he => h e he.1⟩

theorem AttractionConstruction.promised (h : AttractionConstruction n d K) :
    CompleteOn SigmaThree (Promised n d K) (fun e => ODE.LAS (Poly.field n e)) ∧
    CompleteOn PiTwo (Promised n d K) (fun e => ODE.GAS (Poly.field n e)) := by
  obtain ⟨g,hg,h⟩ := h.family
  exact ⟨⟨restrict_upper (Poly.upper n d).2.1 _,hard_of_complete_index Index.cofinite_complete hg
    (fun e => ⟨⟨(h e).1,(h e).2.1⟩,(h e).2.2.1⟩)⟩,
    ⟨restrict_upper (Poly.upper n d).2.2 _,hard_of_complete_index Index.total_complete hg
    (fun e => ⟨⟨(h e).1,(h e).2.1⟩,(h e).2.2.2⟩)⟩⟩

end Stability
