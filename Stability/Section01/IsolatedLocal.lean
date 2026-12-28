import Stability.Section01.Local

/-! # The unique-equilibrium promises in Theorems 1.1 and 3.1

The hypothesis on zeros is global. The equality at the origin is already
part of the polynomial and Taylor domains. We keep the same reduction
when passing from balls to bounded sets and when damping the field.
-/

noncomputable section
namespace Stability.Isolation
open Plane Pad Power Scalar Rates Gaussian PowerPadding

variable {n d k m : ℕ}

def OnlyZero {E : Type} [Zero E] (F : E → E) : Prop := ∀ x, F x = 0 → x = 0

def Input (n d k i : ℕ) : Prop :=
  LocalInput n d k i ∧ OnlyZero (Poly.field n i)

def Family (n d k : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    Input n d k (g e) ∧ (ODE.LS (Poly.field n (g e)) ↔ FiniteRows e)

def Entire (n k i : ℕ) : Prop :=
  ∃ F : Space n → Space n, Accepts i F ∧ ¬ PolynomialField F ∧ Controlled F ∧
    ZeroJet k F ∧ OrbitBound F ∧ OnlyZero F

theorem OnlyZero.damp {F : Space n → Space n} (h : OnlyZero F) :
    OnlyZero (Damping.damp F) :=
  fun x hx => h x ((Damping.zero x).mp hx)

theorem OnlyZero.odd {F : Space n → Space n} (h : OnlyZero F) :
    OnlyZero (PowerPadding.lift m F) := by
  intro x hx
  have he := conjugacy m F x
  rw [hx,map_zero] at he
  apply (Padding.split n).injective
  rw [map_zero]
  refine Prod.ext (h _ (congrArg Prod.fst he.symm)) ?_
  funext i
  have hi : -(((Padding.split n x).2 i)^m) = 0 :=
    congrFun (congrArg Prod.snd he.symm) i
  exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp hi)

theorem Family.succ (h : Family n d k) (hm : Odd m) (hk : k < m) (hd : m < d) :
    Family (n+1) d k := by
  obtain ⟨f,hf,ha⟩ := h
  refine ⟨index n m ∘ f,(index_pr n m).to_comp.comp hf,fun e =>
    ⟨⟨valid_ls hm hk hd (ha e).1.1,?_⟩,(tests hm n _).1.trans (ha e).2⟩⟩
  rw [Function.comp_apply,realizes]
  exact (ha e).1.2.odd

theorem Family.higher (h : Family n d k) (hd : 2*k+1 < d) (r : ℕ) :
    Family (n+r) d k := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.succ (show Odd (2*k+1) from ⟨k,rfl⟩) (by omega) hd

theorem Family.orbits (h : Family n d k) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain n d (g e) ∧
      ZeroJet k (Poly.field n (g e)) ∧ OrbitBound (Poly.field n (g e)) ∧
      OnlyZero (Poly.field n (g e)) ∧ (ODE.LS (Poly.field n (g e)) ↔ FiniteRows e) := by
  obtain ⟨g,hg,ha⟩ := h
  exact ⟨g,hg,fun e => ⟨(ha e).1.1.1,(ha e).1.1.2.1,
    (orbit_bound_iff _).mpr (ha e).1.1.2.2,(ha e).1.2,(ha e).2⟩⟩

theorem Family.polynomial (h : Family n d k) :
    CompleteOn PiThree (Input n d k) (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨g,hg,ha⟩ := h
  obtain ⟨U,hU,hu⟩ := (Poly.upper n d).1
  exact ⟨⟨U,hU,fun i hi => hu i hi.1.1⟩,hard_of_complete_index finiteRows_complete hg ha⟩

theorem Family.entire (h : Family n d k) :
    CompleteOn PiThree (Entire n k) (Taylor.Holds (n := n) ODE.LS) := by
  obtain ⟨U,hU,hu⟩ := (Taylor.upper n).1
  refine ⟨⟨U,hU,fun i ⟨F,hF,_⟩ => hu i ⟨F,hF⟩⟩,fun Q hQ => ?_⟩
  obtain ⟨g,hg,hr⟩ := h.polynomial.2 Q hQ
  obtain ⟨f,hf,ht⟩ := Gaussian.transfer n
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  obtain ⟨⟨⟨hd,hj,hb⟩,hz⟩,he⟩ := hr e
  have h' := ht _ _ hd
  exact ⟨⟨_,h'.accepts,h'.nonpoly,h'.control,h'.jet k hj,
    (orbit_bound_iff _).mpr (h'.images hb),hz.damp⟩,
    he.trans (h'.ls.symm.trans (Taylor.holds_iff h'.accepts ODE.LS).symm)⟩

theorem higher_of_four (h : ∃ L, ∀ d ≥ L, Family 2 d k) :
    ∃ L, ∀ n, (∀ d ≥ L, Family (n+2) d k ∧
      CompleteOn PiThree (Input (n+2) d k) (fun i => ODE.LS (Poly.field (n+2) i))) ∧
      CompleteOn PiThree (Entire (n+2) k) (Taylor.Holds (n := n+2) ODE.LS) := by
  obtain ⟨L,hL⟩ := h
  have step (n d : ℕ) (hd : max L (2*k+2) ≤ d) : Family (n+2) d k := by
    rw [Nat.add_comm]
    exact (hL d (by omega)).higher (by omega) n
  exact ⟨_,fun n => ⟨fun d hd => ⟨step n d hd,(step n d hd).polynomial⟩,
    (step n _ le_rfl).entire⟩⟩

end Stability.Isolation
