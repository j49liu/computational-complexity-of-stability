import Stability.Section01.Promises

/-! The LS reduction alone suffices to propagate the LS promises.
We choose one odd exponent above the order of the jet. Neither the
exponent nor the resulting degree threshold depends on dimension. -/
noncomputable section
namespace Stability.PowerPadding
open Plane Pad Power Scalar Rates Gaussian

def LocalFamily (n d k : ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Computable g ∧ ∀ e,
    LocalInput n d k (g e) ∧ (ODE.LS (Poly.field n (g e)) ↔ FiniteRows e)

variable {n d k : ℕ}

theorem LocalFamily.succ (h : LocalFamily n d k) {m : ℕ}
    (hm : Odd m) (hk : k < m) (hd : m < d) : LocalFamily (n+1) d k := by
  obtain ⟨f,hf,ha⟩ := h
  exact ⟨index n m ∘ f,(index_pr n m).to_comp.comp hf,fun e =>
    ⟨valid_ls hm hk hd (ha e).1,(tests hm n _).1.trans (ha e).2⟩⟩

theorem LocalFamily.higher (h : LocalFamily 2 d k) (hd : 2*k+1 < d) (n : ℕ) :
    LocalFamily (n+2) d k := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.succ (show Odd (2*k+1) from ⟨k,rfl⟩) (by omega) hd

theorem LocalFamily.polynomial (h : LocalFamily n d k) :
    CompleteOn PiThree (LocalInput n d k) (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨U,hU,hu⟩ := (Poly.upper n d).1
  exact ⟨⟨U,hU,fun e he => hu e he.1⟩,hard_of_complete_index finiteRows_complete hf ha⟩

theorem LocalFamily.exact (h : LocalFamily n d k) :
    CompleteOn PiThree (Poly.Domain n d) (fun i => ODE.LS (Poly.field n i)) :=
  h.polynomial.enlarge (fun _ hi => hi.1) (Poly.upper n d).1

theorem LocalFamily.gaussian (h : LocalFamily n d k) :
    CompleteOn PiThree (Gaussian.Valid (n := n) (fun F => ZeroJet k F ∧ BoundedImages F))
      (Taylor.Holds (n := n) ODE.LS) :=
  Gaussian.ls_with_jet (d := d) h.polynomial.2

theorem higher_local_families (k : ℕ) (h : ∃ d₀, ∀ d ≥ d₀, LocalFamily 2 d k) :
    ∃ d₀, ∀ n, ∀ d ≥ d₀, LocalFamily (n+2) d k := by
  obtain ⟨L,hL⟩ := h
  refine ⟨max L (2*k+2),fun n d hd => ?_⟩
  exact (hL d (by omega)).higher (by omega) n

end Stability.PowerPadding
