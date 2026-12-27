import Stability.Section11.GaussianTransfer

/-! # Corollary 11.1 for entire Taylor programs

The reductions take the polynomial hardness statements as arguments.
The Gaussian transformation, including its Taylor names, boundedness
and global Lipschitz estimate, needs no construction hypotheses. -/
noncomputable section
namespace Stability.Gaussian
open Plane Pad Power Scalar Rates

variable {n d k : ℕ} {K : ℝ}

/-- The new field is globally Lipschitz and nonpolynomial. Additional
promises on the polynomial construction are recorded separately in P. -/
def Valid (P : (Space n → Space n) → Prop) (i : ℕ) :=
  ∃ F : Space n → Space n, Accepts i F ∧ ¬ PolynomialField F ∧
    (∃ L, LipschitzWith L F) ∧ P F

theorem classify {D : ℕ → Prop} {C : (ℕ → Prop) → Prop}
    {P Q : (Space n → Space n) → Prop}
    (hu : Upper C (Domain n) (Taylor.Holds Q))
    (hp : Hard C D (fun e => Q (Poly.field n e)))
    (hd : ∀ e, D e → Poly.Domain n d e)
    (hv : ∀ {e i}, D e → Transfer (Poly.field n e) i → P (Damping.damp (Poly.field n e)))
    (he : ∀ {F : Space n → Space n} {i}, Transfer F i → (Q (Damping.damp F) ↔ Q F)) :
    CompleteOn C (Valid P) (Taylor.Holds Q) := by
  obtain ⟨U,hU,h⟩ := hu
  refine ⟨⟨U,hU,fun e he => ?_⟩,?_⟩
  · obtain ⟨_,ha,_⟩ := he
    exact h e ⟨_,ha⟩
  intro A hA
  obtain ⟨g,hg,hr⟩ := hp A hA
  obtain ⟨f,hf,hf'⟩ := transfer n
  refine ⟨f ∘ g,hf.to_comp.comp hg,?_⟩
  intro e
  obtain ⟨hD,hQ⟩ := hr e
  have ht := hf' _ _ (hd _ hD)
  obtain ⟨_,L,_,hl⟩ := ht.control
  exact ⟨⟨_,ht.accepts,ht.nonpoly,⟨L,hl⟩,hv hD ht⟩,
    hQ.trans ((he ht).symm.trans (Taylor.holds_iff ht.accepts Q).symm)⟩

/-- The three classifications under the global Lipschitz and
nonpolynomial restrictions. -/
theorem corollary (h : PolynomialResult n d) :
    CompleteOn PiThree (Valid (n := n) (fun _ => True)) (Taylor.Holds (n := n) ODE.LS) ∧
    CompleteOn SigmaThree (Valid (n := n) (fun _ => True)) (Taylor.Holds (n := n) ODE.LAS) ∧
    CompleteOn PiTwo (Valid (n := n) (fun _ => True)) (Taylor.Holds (n := n) ODE.GAS) := by
  obtain ⟨u,v,w⟩ := Taylor.upper n
  exact ⟨classify (d := d) u h.1.2 (fun _ h => h) (fun _ _ => trivial) (fun t => t.ls),
    classify (d := d) v h.2.1.2 (fun _ h => h) (fun _ _ => trivial) (fun t => t.las),
    classify (d := d) w h.2.2.2 (fun _ h => h) (fun _ _ => trivial) (fun t => t.gas)⟩

/-- The project’s attraction construction already carries the growth
and derivative promises. -/
theorem attraction (h : AttractionConstruction n d K) :
    CompleteOn SigmaThree (Valid (Restricted (n := n) K)) (Taylor.Holds (n := n) ODE.LAS) ∧
    CompleteOn PiTwo (Valid (Restricted (n := n) K)) (Taylor.Holds (n := n) ODE.GAS) := by
  obtain ⟨_,v,w⟩ := Taylor.upper n
  obtain ⟨ha,hg⟩ := h.promised
  exact ⟨classify (d := d) v ha.2 (fun _ h => h.1)
      (fun h t => t.growth _ h.2) (fun t => t.las),
    classify (d := d) w hg.2 (fun _ h => h.1)
      (fun h t => t.growth _ h.2) (fun t => t.gas)⟩

/-- The full LS promise in Corollary 11.1 passes through the compiler. -/
theorem ls_with_jet
    (hp : Hard PiThree (fun e => Poly.Domain n d e ∧ ZeroJet k (Poly.field n e) ∧
      BoundedImages (Poly.field n e)) (fun e => ODE.LS (Poly.field n e))) :
    CompleteOn PiThree (Valid (n := n) (fun F => ZeroJet k F ∧ BoundedImages F))
      (Taylor.Holds (n := n) ODE.LS) :=
  classify (d := d) (Taylor.upper n).1 hp (fun _ h => h.1)
    (fun h t => ⟨t.jet _ h.2.1,t.images h.2.2⟩) (fun t => t.ls)

/-- Arbitrary finite vanishing jets pass to the attraction problems as well. -/
theorem attraction_with_jet
    (ha : Hard SigmaThree (fun e => Promised n d K e ∧ ZeroJet k (Poly.field n e))
      (fun e => ODE.LAS (Poly.field n e)))
    (hg : Hard PiTwo (fun e => Promised n d K e ∧ ZeroJet k (Poly.field n e))
      (fun e => ODE.GAS (Poly.field n e))) :
    CompleteOn SigmaThree (Valid (n := n) (fun F => ZeroJet k F ∧ Restricted K F))
      (Taylor.Holds (n := n) ODE.LAS) ∧
    CompleteOn PiTwo (Valid (n := n) (fun F => ZeroJet k F ∧ Restricted K F))
      (Taylor.Holds (n := n) ODE.GAS) :=
  ⟨classify (d := d) (Taylor.upper n).2.1 ha (fun _ h => h.1.1)
      (fun h t => ⟨t.jet _ h.2,t.growth _ h.1.2⟩) (fun t => t.las),
    classify (d := d) (Taylor.upper n).2.2 hg (fun _ h => h.1.1)
      (fun h t => ⟨t.jet _ h.2,t.growth _ h.1.2⟩) (fun t => t.gas)⟩

end Stability.Gaussian
