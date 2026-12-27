import Stability.Section10.DegreeTransfer
import Stability.Section10.MomentTheorem
import Stability.Section04.AttractionConstruction

/-! # The simultaneous family in Corollary 10.2

The lift supplies uniform forward bounds from the inward inequality. -/
noncomputable section
namespace Stability.DegreePad
open Plane Pad Power Scalar Rates
variable {n m d D : ℕ}

open Moments.Polynomial (rows Inward encoded_lift original_rows)

def Promise (n d i : ℕ) : Prop :=
  Poly.Domain n d i ∧ ODE.LS (Poly.field n i) ∧ Uniform (Poly.field n i) ∧
  (∀ x, Poly.field n i x = 0 ↔ x = 0) ∧ Trivial (Poly.field n i)

theorem promise_of {i : ℕ} (hd : Poly.Domain n d i) (hs : ODE.LS (Poly.field n i))
    (hb : Uniform (Poly.field n i)) (hp : Trivial (Poly.field n i)) : Promise n d i :=
  ⟨hd,hs,hb,fun x => ⟨hp.only_zero x,fun h => by rw [h]; exact hd.1⟩,hp⟩

def Family (n d : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Promise n d (g e) ∧
    (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
    (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e)

def Source (n D : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n D (g e) ∧
    HasFDerivAt (𝕜 := ℝ) (Poly.field n (g e)) 0 0 ∧ Inward D (rows n (g e)) ∧
    Trivial (Poly.field n (g e)) ∧ ODE.LS (Poly.field n (g e)) ∧
    (ODE.LAS (Poly.field n (g e)) ↔ Index.Cofinite e) ∧
    (ODE.GAS (Poly.field n (g e)) ↔ Index.Total e)

theorem Source.quadratic (h : Source n D) (hd : 2 ≤ D) :
    ∃ m, m+2 = (n+2+D).choose D - 1 ∧ Family m 2 := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨m,hm,u,f,hf,hf'⟩ := encoded_lift n hd
  refine ⟨m,hm,f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨hD,hz,hi,hp,hs,ha,hg'⟩ := h e
  have hl := ((Endpoint.Code.exactDegree_iff _ (by omega : 0 < D)).mp hD.2).1
  obtain ⟨h₂,t⟩ := hf' _ hl hD.1 hz
  let p := (sep n).symm.toContinuousLinearEquiv
  have he := original_rows n (g e)
  have he' := Moments.Polynomial.inverse_field p he
  have c := Preserves.linear p.symm he'
  exact ⟨promise_of h₂ (t.ls.mpr (c.ls.mpr hs)) (t.bounded hi)
    (t.no_returns (c.periodic hp)),t.las.trans (c.las.trans ha),
    (t.gas hi).trans (c.gas.trans hg')⟩


theorem Family.move (h : Family n D) {g : ℕ → ℕ} (hg : Primrec g)
    (he : ∀ i, Poly.Domain n D i → Poly.Domain m d (g i) ∧
      Preserves (Poly.field m (g i)) (Poly.field n i)) : Family m d := by
  obtain ⟨f,hf,h⟩ := h
  refine ⟨g ∘ f,hg.to_comp.comp hf,fun e => ?_⟩
  obtain ⟨⟨hD,hs,hb,_,hp⟩,ha,ht⟩ := h e
  obtain ⟨hd,t⟩ := he _ hD
  exact ⟨promise_of hd (t.ls.mpr hs) (t.bounded hb) (t.periodic hp),
    t.las.trans ha,t.gas.trans ht⟩

def Classification (n : ℕ) (P : ℕ → Prop) :=
  CompleteOn SigmaThree P (fun i => ODE.LAS (Poly.field n i)) ∧
  CompleteOn PiTwo P (fun i => ODE.GAS (Poly.field n i))

theorem Family.classify (h : Family n d) (P : ℕ → Prop)
    (h₁ : ∀ i, Promise n d i → P i) (h₂ : ∀ i, P i → Poly.Domain n d i) :
    Classification n P := by
  obtain ⟨g,hg,h⟩ := h
  obtain ⟨_,⟨a,ha,ha'⟩,b,hb,hb'⟩ := Poly.upper n d
  exact ⟨⟨⟨a,ha,fun i hi => ha' i (h₂ i hi)⟩,
    hard_of_complete_index Index.cofinite_complete hg (fun e => ⟨h₁ _ (h e).1,(h e).2.1⟩)⟩,
    ⟨⟨b,hb,fun i hi => hb' i (h₂ i hi)⟩,
    hard_of_complete_index Index.total_complete hg (fun e => ⟨h₁ _ (h e).1,(h e).2.2⟩)⟩⟩

end Stability.DegreePad
