import Stability.Section11.LocalClassification
import Stability.Section02.LocalReduction

/-! # Corollary 11.1 with strict infinite tails

Both directions of the change in cutoff convention are computable.
On local inputs, an answer and all additional promises depend only on
the germ. On entire inputs the global field itself is preserved. -/
noncomputable section
namespace Stability.StrictTaylor
open Plane Pad Power Scalar Rates IndexTest Gaussian
variable {n e d k : ℕ} {K : ℝ} {C : (ℕ → Prop) → Prop}
    {F G : Space n → Space n} {P R : (Space n → Space n) → Prop}

theorem Entire.unique (h : Entire e F) (h' : Entire e G) : F = G := by
  obtain ⟨_,_,hi⟩ := to_entire n
  exact (hi _ _ h).unique (hi _ _ h')

theorem Entire.holds (h : Entire e F) (P : (Space n → Space n) → Prop) :
    Holds Entire P e ↔ P F := by
  constructor
  · rintro ⟨G,hG,hp⟩
    exact hG.unique h ▸ hp
  exact fun hp => ⟨F,h,hp⟩

theorem Accepts.germ (h : Accepts e F) (h' : Accepts e G) : F =ᶠ[nhds 0] G := by
  obtain ⟨_,_,hi⟩ := to_local n
  exact (hi _ _ h).germ (hi _ _ h')

theorem Accepts.ls (h : Accepts e F) : Holds Accepts (ODE.LS (E := Space n)) e ↔ ODE.LS F := by
  obtain ⟨_,_,hi⟩ := to_local n
  exact ⟨fun ⟨G,hG,hp⟩ => (hi _ _ h).ls.mp ⟨G,hi _ _ hG,hp⟩,
    fun hp => ⟨F,h,hp⟩⟩

theorem Accepts.las (h : Accepts e F) :
    Holds Accepts (ODE.LAS (E := Space n)) e ↔ ODE.LAS F := by
  obtain ⟨_,_,hi⟩ := to_local n
  exact ⟨fun ⟨G,hG,hp⟩ => (hi _ _ h).las.mp ⟨G,hi _ _ hG,hp⟩,
    fun hp => ⟨F,h,hp⟩⟩

def EntirePromise (k : ℕ) (R : (Space n → Space n) → Prop) (F : Space n → Space n) :=
  ¬ PolynomialField F ∧ (∃ L, LipschitzWith L F) ∧ ZeroJet k F ∧ R F

def LocalPromise (k : ℕ) (F : Space n → Space n) :=
  ¬ LocalTaylor.PolynomialGerm F ∧ ZeroJet k F

theorem Accepts.promise (h : Accepts e F) :
    Holds (Accepts (n := n)) (LocalPromise k) e ↔ LocalPromise k F := by
  constructor
  · rintro ⟨G,hG,hp,hz⟩
    have he := hG.germ h
    exact ⟨(LocalTaylor.polynomial_germ_congr he).not.mp hp,
      (LocalTaylor.zero_jet_congr he).mp hz⟩
  exact fun hp => ⟨F,h,hp⟩

def Both (p : ℕ → (Space n → Space n) → Prop) (C : (ℕ → Prop) → Prop)
    (P R : (Space n → Space n) → Prop) :=
  CompleteOn C (Domain p) (Holds p P) ∧ CompleteOn C (Holds p R) (Holds p P)

private theorem transfer {p q : ℕ → (Space n → Space n) → Prop}
    (hf : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e F, p e F → q (f e) F)
    (hp : ∀ {i F}, p i F → (Holds p P i ↔ P F))
    (hq : ∀ {i F}, q i F → (Holds q P i ↔ P F))
    (hu : Upper C (Domain q) (Holds q P))
    (hh : Hard C (Holds p R) (Holds p P)) :
    Both q C P R := by
  obtain ⟨f,hf,hi⟩ := hf
  have hsub : ∀ e, Holds q R e → Domain q e := fun _ ⟨F,hF,_⟩ => ⟨F,hF⟩
  have hs : CompleteOn C (Holds q R) (Holds q P) := by
    constructor
    · obtain ⟨U,hU,ht⟩ := hu
      exact ⟨U,hU,fun i h => ht i (hsub i h)⟩
    intro A hA
    obtain ⟨g,hg,hr⟩ := hh A hA
    refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
    obtain ⟨⟨F,hF,hR⟩,he⟩ := hr e
    have ht := hi _ _ hF
    exact ⟨⟨F,ht,hR⟩,he.trans ((hp hF).trans (hq ht).symm)⟩
  exact ⟨hs.enlarge hsub hu,hs⟩

theorem entire_transfer
    (hu : Upper C (Domain (Entire (n := n))) (Holds Entire P))
    (hh : Hard C (Gaussian.Valid (n := n) (fun F => ZeroJet k F ∧ R F)) (Taylor.Holds P)) :
    Both Entire C P (EntirePromise k R) :=
  transfer (from_entire n) (fun h => Taylor.holds_iff h P) (fun h => h.holds P) hu hh

/-- Physical dimension n + 4, for any prescribed finite jet. -/
theorem ls_complete (n k : ℕ) :
    Both Entire PiThree (ODE.LS (E := Space (n+2))) (EntirePromise k BoundedImages) ∧
    Both Accepts PiThree (ODE.LS (E := Space (n+2))) (LocalPromise k) := by
  obtain ⟨_,ht⟩ := lyapunov_stability k
  exact ⟨entire_transfer (entire_upper _).1 (ht n).gaussian.2,
    transfer (from_local _) LocalTaylor.Accepts.ls Accepts.ls (local_upper _).1
      (LocalTaylor.ls_complete n k).2.2⟩

theorem las_with_jet
    (h : Hard SigmaThree (PowerPadding.AttractionInput n d k K)
      (fun e => ODE.LAS (Poly.field n e))) :
    Both Entire SigmaThree (ODE.LAS (E := Space n)) (EntirePromise k (Restricted K)) ∧
    Both Accepts SigmaThree (ODE.LAS (E := Space n)) (LocalPromise k) := by
  obtain ⟨ha,hl⟩ := LocalTaylor.las_with_jet h
  exact ⟨entire_transfer (entire_upper _).2.1 ha.2,
    transfer (from_local _) LocalTaylor.Accepts.las Accepts.las (local_upper _).2 hl.2.2⟩

theorem gas_with_jet
    (h : Hard PiTwo (PowerPadding.AttractionInput n d k K)
      (fun e => ODE.GAS (Poly.field n e))) :
    Both Entire PiTwo (ODE.GAS (E := Space n)) (EntirePromise k (Restricted K)) := by
  apply entire_transfer (entire_upper n).2.2
  exact (Gaussian.classify (d := d) (Taylor.upper n).2.2 h (fun _ h => h.1.1)
    (P := fun F => ZeroJet k F ∧ Restricted K F)
    (fun h t => ⟨t.jet _ h.2,t.growth _ h.1.2⟩) (fun t => t.gas)).2

end Stability.StrictTaylor
