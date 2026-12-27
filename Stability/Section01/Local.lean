import Stability.Section01.LocalOrbit

/-! Theorem 3.1 and the LS part of Corollary 11.1, conditional only on
the four-dimensional reduction at each prescribed jet order. The
numerical parameter n counts additional coordinates beyond the first
two, as in the common sparse-list and Taylor encodings. -/
noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Scalar Rates Gaussian

/-- The polynomial promise without a restriction on degree. -/
def LocalList (n k i : ℕ) :=
  Poly.All n i ∧ ZeroJet k (Poly.field n i) ∧ BoundedImages (Poly.field n i)

/-- The same promise for entire Taylor names. -/
def LocalEntire (n k i : ℕ) :=
  ∃ F : Space n → Space n, Accepts i F ∧ ZeroJet k F ∧ BoundedImages F

/-- The strongest analytic promise. -/
def LocalGaussian (n k : ℕ) :=
  Gaussian.Valid (n := n) (fun F => ZeroJet k F ∧ BoundedImages F)

structure LocalConsequences (n d₀ k : ℕ) : Prop where
  family : ∀ d ≥ d₀, LocalFamily n d k
  exact_promised : ∀ d ≥ d₀,
    CompleteOn PiThree (LocalInput n d k) (fun i => ODE.LS (Poly.field n i))
  exact : ∀ d ≥ d₀,
    CompleteOn PiThree (Poly.Domain n d) (fun i => ODE.LS (Poly.field n i))
  lists_promised : CompleteOn PiThree (LocalList n k) (fun i => ODE.LS (Poly.field n i))
  lists : CompleteOn PiThree (Poly.All n) (fun i => ODE.LS (Poly.field n i))
  entire_promised : CompleteOn PiThree (LocalEntire n k) (Taylor.Holds (n := n) ODE.LS)
  entire : CompleteOn PiThree (Domain n) (Taylor.Holds (n := n) ODE.LS)
  nonpoly : CompleteOn PiThree (Nonexpansion.Nonpoly n) (Taylor.Holds (n := n) ODE.LS)
  lipschitz : CompleteOn PiThree (Gaussian.Valid (n := n) (fun _ => True))
    (Taylor.Holds (n := n) ODE.LS)
  gaussian : CompleteOn PiThree (LocalGaussian n k) (Taylor.Holds (n := n) ODE.LS)
  controlled : CompleteOn PiThree (ControlledInput n k) (Taylor.Holds (n := n) ODE.LS)

variable {n d₀ k : ℕ}

/-- Every intermediate domain inherits the same completeness result.
The upper-bound algorithm is valid on the larger domain. -/
theorem intermediate {A B C P : ℕ → Prop} (h : CompleteOn PiThree A P)
    (hu : Upper PiThree C P) (ha : ∀ i, A i → B i) (hb : ∀ i, B i → C i) :
    CompleteOn PiThree B P := by
  obtain ⟨U,hU,ht⟩ := hu
  exact h.enlarge ha ⟨U,hU,fun i hi => ht i (hb i hi)⟩

theorem analytic_intermediate {B : ℕ → Prop}
    (h : CompleteOn PiThree (LocalGaussian n k) (Taylor.Holds (n := n) ODE.LS))
    (ha : ∀ i, LocalGaussian n k i → B i) (hb : ∀ i, B i → Domain n i) :
    CompleteOn PiThree B (Taylor.Holds (n := n) ODE.LS) :=
  intermediate h (Taylor.upper n).1 ha hb

theorem consequences (h : ∀ d ≥ d₀, LocalFamily n d k) :
    LocalConsequences n d₀ k := by
  have p := (h _ le_rfl).polynomial
  have g : CompleteOn PiThree (LocalGaussian n k) (Taylor.Holds (n := n) ODE.LS) :=
    (h _ le_rfl).gaussian
  refine ⟨h,fun d hd => (h d hd).polynomial,fun d hd => (h d hd).exact,?_,?_,?_,?_,?_,?_,g,(h _ le_rfl).controlled⟩
  · exact intermediate p (Poly.all_upper n).1 (fun _ hi => ⟨hi.1.1,hi.2⟩) (fun _ hi => hi.1)
  · exact p.enlarge (fun _ hi => hi.1.1) (Poly.all_upper n).1
  · exact analytic_intermediate g
      (fun _ ⟨F,hF,_,_,hv⟩ => ⟨F,hF,hv⟩) (fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩)
  · exact g.enlarge (fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩) (Taylor.upper n).1
  · exact analytic_intermediate g
      (fun _ ⟨F,hF,hp,_⟩ => ⟨F,hF,hp⟩) (fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩)
  · exact analytic_intermediate g
      (fun _ ⟨F,hF,hp,hl,_⟩ => ⟨F,hF,hp,hl,trivial⟩) (fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩)

/-- Physical dimension n + 4, with a common degree threshold for all n. -/
theorem local_from_four
    (h : ∀ k, ∃ d₀, ∀ d ≥ d₀, ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
      LocalInput 2 d k (g e) ∧ (ODE.LS (Poly.field 2 (g e)) ↔ FiniteRows e)) (k : ℕ) :
    ∃ d₀, ∀ n, LocalConsequences (n+2) d₀ k := by
  obtain ⟨d₀,h₀⟩ := higher_local_families k (h k)
  exact ⟨d₀,fun n => consequences (h₀ n)⟩

end Stability.PowerPadding
