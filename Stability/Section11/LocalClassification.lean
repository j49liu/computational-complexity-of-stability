import Stability.Section02.LocalIndex
import Stability.Section11.LocalPromises
import Stability.Section03.LSTheorem

/-! # Corollary 11.1 for local Taylor programs

Both local problems inherit their lower bounds from entire names.
The LS classification uses the proved four-dimensional construction.
For LAS we isolate precisely the lower bound needed from the attraction
construction. The local and entire upper bounds are unconditional. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Scalar Rates
variable {n d k : ℕ} {K : ℝ} {C : (ℕ → Prop) → Prop}
    {P : (Space n → Space n) → Prop}

/-- The unrestricted domain and the smaller domain excluding every
polynomial germ and requiring a prescribed vanishing jet. -/
def Classification (C : (ℕ → Prop) → Prop) (k : ℕ) (P : (Space n → Space n) → Prop) :=
  CompleteOn C (Domain n) (Holds P) ∧ CompleteOn C (Promised n k) (Holds P)

theorem hard_of_entire {D E : ℕ → Prop} (hp : Hard C D (Taylor.Holds P))
    (hv : ∀ i, D i → ∃ F, Power.Accepts (n := n) i F ∧
      ∀ j, Accepts j F → E j)
    (he : ∀ {i F}, Accepts i F → (Holds P i ↔ P F)) :
    Hard C E (Holds P) := by
  obtain ⟨f,hf,hi⟩ := of_entire n
  intro Q hQ
  obtain ⟨g,hg,hr⟩ := hp Q hQ
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨hd,hq⟩ := hr e
  obtain ⟨F,hF,hv⟩ := hv _ hd
  have hl := hi _ _ hF
  exact ⟨hv _ hl,hq.trans ((Taylor.holds_iff hF P).trans (he hl).symm)⟩

theorem classify {D : ℕ → Prop} (hu : Upper C (Domain n) (Holds P))
    (hp : Hard C D (Taylor.Holds P))
    (hv : ∀ i, D i → ∃ F : Space n → Space n,
      Power.Accepts i F ∧ ¬ PolynomialField F ∧ Gaussian.ZeroJet k F)
    (he : ∀ {i F}, Accepts i F → (Holds P i ↔ P F)) :
    Classification C k P := by
  have hh : Hard C (Promised n k) (Holds P) := by
    apply hard_of_entire hp _ he
    intro i hi
    obtain ⟨F,hF,hp,hz⟩ := hv i hi
    exact ⟨F,hF,fun _ hl => ⟨F,hl,(polynomial_germ_iff hF).not.mpr hp,hz⟩⟩
  have hsub : ∀ e, Promised n k e → Domain n e := fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩
  obtain ⟨Q,hQ,h⟩ := hu
  have hs : CompleteOn C (Promised n k) (Holds P) :=
    ⟨⟨Q,hQ,fun e h' => h e (hsub e h')⟩,hh⟩
  exact ⟨hs.enlarge hsub ⟨Q,hQ,h⟩,hs⟩

/-- Physical dimension n + 4. -/
theorem ls_complete (n k : ℕ) : Classification PiThree k (ODE.LS (E := Space (n+2))) := by
  obtain ⟨_,ht⟩ := lyapunov_stability k
  exact classify (upper _).1 (ht n).gaussian.2
    (fun _ ⟨F,hF,hp,_,hz,_⟩ => ⟨F,hF,hp,hz⟩) Accepts.ls

/-- No extra promises are needed to transfer the plain LAS lower bound. -/
theorem las_of_entire (h : Hard SigmaThree (Power.Domain n) (Taylor.Holds (n := n) ODE.LAS)) :
    CompleteOn SigmaThree (Domain n) (Holds (n := n) ODE.LAS) :=
  ⟨(upper n).2,hard_of_entire h (fun _ ⟨F,hF⟩ => ⟨F,hF,fun _ hl => ⟨F,hl⟩⟩) Accepts.las⟩

theorem las_of_polynomial
    (h : Hard SigmaThree (Poly.Domain n d) (fun e => ODE.LAS (Poly.field n e))) :
    CompleteOn SigmaThree (Domain n) (Holds (n := n) ODE.LAS) :=
  las_of_entire (Taylor.of_polynomial (P := ODE.LAS) h)

/-- The Gaussian compiler turns the promised LAS reduction alone into
the entire and local nonpolynomial classifications, independently of GAS. -/
theorem las_with_jet
    (h : Hard SigmaThree (PowerPadding.AttractionInput n d k K)
      (fun e => ODE.LAS (Poly.field n e))) :
    CompleteOn SigmaThree
      (Gaussian.Valid (n := n) (fun F => Gaussian.ZeroJet k F ∧ Restricted K F))
      (Taylor.Holds (n := n) ODE.LAS) ∧
    Classification SigmaThree k (ODE.LAS (E := Space n)) := by
  have ha : CompleteOn SigmaThree
      (Gaussian.Valid (n := n) (fun F => Gaussian.ZeroJet k F ∧ Restricted K F))
      (Taylor.Holds (n := n) ODE.LAS) :=
    Gaussian.classify (d := d) (Taylor.upper n).2.1 h (fun _ h => h.1.1)
      (fun h t => ⟨t.jet _ h.2,t.growth _ h.1.2⟩) (fun t => t.las)
  exact ⟨ha,classify (upper n).2 ha.2
    (fun _ ⟨F,hF,hp,_,hz,_⟩ => ⟨F,hF,hp,hz⟩) Accepts.las⟩

theorem las_of_strong_entire (h : PowerPadding.StrongEntire n k K) :
    Classification SigmaThree k (ODE.LAS (E := Space n)) :=
  classify (upper n).2 h.2.1.2
    (fun _ ⟨F,hF,hp,_,hz,_⟩ => ⟨F,hF,hp,hz⟩) Accepts.las

end Stability.LocalTaylor
