import Stability.Section01.Preservation
import Stability.Section11.GaussianCorollary

/-!
# Strong polynomial and entire statements from two four-dimensional families

The degree threshold can depend on the growth constant and jet order.
It does not depend on the number of added coordinates. The two attraction
reductions use a single polynomial family.
-/

noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Scalar Rates Gaussian

variable {n m d k : ℕ} {K : ℝ}

structure Families (n d k : ℕ) (K : ℝ) : Prop where
  localTest : ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    LocalInput n d k (g e) ∧ (ODE.LS (Poly.field n (g e)) ↔ FiniteRows e)
  attraction : ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    AttractionInput n d k K (g e) ∧
    (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
    (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e)

theorem Families.succ (h : Families n d k K) (hm : Odd m) (hm' : 1 < m)
    (hk : k < m) (hd : m < d) (hK : 1 ≤ K) : Families (n+1) d k K := by
  obtain ⟨f,hf,ha⟩ := h.localTest
  obtain ⟨g,hg,hb⟩ := h.attraction
  refine ⟨⟨index n m ∘ f,(index_pr n m).to_comp.comp hf,fun e => ?_⟩,
    ⟨index n m ∘ g,(index_pr n m).to_comp.comp hg,fun e => ?_⟩⟩
  · exact ⟨valid_ls hm hk hd (ha e).1,(tests hm n _).1.trans (ha e).2⟩
  · exact ⟨valid_attraction hm hm' hk hd hK (hb e).1,
      (tests hm n _).2.1.trans (hb e).2.1,(tests hm n _).2.2.trans (hb e).2.2⟩

theorem Families.higher (h : Families 2 d k K) (hd : 2*k+3 < d) (hK : 1 ≤ K) (n : ℕ) :
    Families (n+2) d k K := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact ih.succ (show Odd (2*k+3) from ⟨k+1,by omega⟩) (by omega)
      (by omega) hd hK

def StrongPolynomial (n d k : ℕ) (K : ℝ) : Prop :=
  CompleteOn PiThree (LocalInput n d k) (fun i => ODE.LS (Poly.field n i)) ∧
  CompleteOn SigmaThree (AttractionInput n d k K) (fun i => ODE.LAS (Poly.field n i)) ∧
  CompleteOn PiTwo (AttractionInput n d k K) (fun i => ODE.GAS (Poly.field n i))

def StrongEntire (n k : ℕ) (K : ℝ) : Prop :=
  CompleteOn PiThree (Valid (n := n) (fun F => ZeroJet k F ∧ BoundedImages F))
    (Taylor.Holds (n := n) ODE.LS) ∧
  CompleteOn SigmaThree (Valid (n := n) (fun F => ZeroJet k F ∧ Restricted K F))
    (Taylor.Holds (n := n) ODE.LAS) ∧
  CompleteOn PiTwo (Valid (n := n) (fun F => ZeroJet k F ∧ Restricted K F))
    (Taylor.Holds (n := n) ODE.GAS)

private theorem narrow {C : (ℕ → Prop) → Prop} {D U P : ℕ → Prop}
    (h : Upper C D P) (hu : ∀ e, U e → D e) : Upper C U P := by
  obtain ⟨Q,hQ,he⟩ := h
  exact ⟨Q,hQ,fun e h' => he e (hu e h')⟩

theorem Families.polynomial (h : Families n d k K) : StrongPolynomial n d k K := by
  obtain ⟨f,hf,ha⟩ := h.localTest
  obtain ⟨g,hg,hb⟩ := h.attraction
  obtain ⟨hl,hs,ht⟩ := Poly.upper n d
  exact ⟨⟨narrow hl (fun _ v => v.1),hard_of_complete_index finiteRows_complete hf ha⟩,
    ⟨narrow hs (fun _ v => v.1.1),hard_of_complete_index Index.cofinite_complete hg
      (fun e => ⟨(hb e).1,(hb e).2.1⟩)⟩,
    ⟨narrow ht (fun _ v => v.1.1),hard_of_complete_index Index.total_complete hg
      (fun e => ⟨(hb e).1,(hb e).2.2⟩)⟩⟩

theorem StrongPolynomial.entire (h : StrongPolynomial n d k K) : StrongEntire n k K :=
  ⟨ls_with_jet (d := d) h.1.2,attraction_with_jet (d := d) h.2.1.2 h.2.2.2⟩

theorem promises_from_four (hK : 1 ≤ K)
    (h : ∃ d₀, ∀ d ≥ d₀, Families 2 d k K) :
    ∃ d₀, ∀ n, StrongEntire (n+2) k K ∧ ∀ d ≥ d₀, StrongPolynomial (n+2) d k K := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N (2*k+4),fun n => ?_⟩
  have hp (d : ℕ) (hd : max N (2*k+4) ≤ d) : StrongPolynomial (n+2) d k K :=
    ((hN d (by omega)).higher (by omega) hK n).polynomial
  exact ⟨(hp _ le_rfl).entire,hp⟩

end Stability.PowerPadding
