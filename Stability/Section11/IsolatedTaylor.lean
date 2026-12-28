import Stability.Section01.IsolatedLocal
import Stability.Section11.LocalStrict

/-! # Corollary 11.1 with the unique-equilibrium promise

A local program in the reduction has an entire representative with
the stated global properties. Its answer depends only on the germ.
-/
noncomputable section
namespace Stability.Isolation
open Plane Pad Power Scalar Rates PowerPadding Gaussian

variable {n d k : ℕ} {K : ℝ} {C : (ℕ → Prop) → Prop}
  {P : (Space n → Space n) → Prop} {F : Space n → Space n}

def Dynamics (F : Space n → Space n) := OnlyZero F ∧ OrbitBound F

theorem restricted_dynamics (hk : 1 < K) (h : Restricted K F) : Dynamics F := by
  refine ⟨fun x => (h.1 x).mp,(orbit_bound_iff _).mpr fun R =>
    ⟨K * R,fun x hx => ⟨(h.2.2 x).1,fun γ hγ t ht => ?_⟩⟩⟩
  exact ((h.2.2 x).2 γ hγ t ht).trans (mul_le_mul_of_nonneg_left hx (by linarith))

def Names (n k : ℕ) :=
  Valid (n := n) (fun F => ZeroJet k F ∧ Dynamics F)

theorem Family.names (h : Family n d k) :
    CompleteOn PiThree (Names n k) (Taylor.Holds (n := n) ODE.LS) := by
  apply Gaussian.classify (d := d) (Taylor.upper n).1 h.polynomial.2
    (fun _ h => h.1.1) _ (fun t => t.ls)
  intro i j hi t
  exact ⟨t.jet _ hi.1.2.1,hi.2.damp,(orbit_bound_iff _).mpr (t.images hi.1.2.2)⟩

def LocalNames (n k : ℕ) := IndexTest.Holds (StrictTaylor.Accepts (n := n))
  (fun F => StrictTaylor.LocalPromise k F ∧ OnlyZero F)

theorem local_transfer (h : Hard C (Names n k) (Taylor.Holds P))
    (hu : Upper C (IndexTest.Domain (StrictTaylor.Accepts (n := n)))
      (IndexTest.Holds StrictTaylor.Accepts P))
    (he : ∀ {i F}, StrictTaylor.Accepts i F → (IndexTest.Holds StrictTaylor.Accepts P i ↔ P F)) :
    CompleteOn C (LocalNames n k) (IndexTest.Holds StrictTaylor.Accepts P) := by
  obtain ⟨Q,hQ,hq⟩ := hu
  refine ⟨⟨Q,hQ,fun i ⟨F,hF,_⟩ => hq i ⟨F,hF⟩⟩,?_⟩
  obtain ⟨f,hf,ht⟩ := LocalTaylor.of_entire n
  obtain ⟨g,hg,hg'⟩ := StrictTaylor.from_local n
  intro A hA
  obtain ⟨u,hu,hr⟩ := h A hA
  refine ⟨g ∘ f ∘ u,hg.to_comp.comp (hf.to_comp.comp hu),fun e => ?_⟩
  obtain ⟨⟨F,hF,hp,_,hj,hz,_⟩,ha⟩ := hr e
  have hl := hg' _ _ (ht _ _ hF)
  exact ⟨⟨F,hl,⟨(LocalTaylor.polynomial_germ_iff hF).not.mpr hp,hj⟩,hz⟩,
    ha.trans ((Taylor.holds_iff hF P).trans (he hl).symm)⟩

def Analytic (n k : ℕ) : Prop :=
  StrictTaylor.Both StrictTaylor.Entire PiThree (ODE.LS (E := Space n))
    (StrictTaylor.EntirePromise k Dynamics) ∧
  StrictTaylor.Both StrictTaylor.Entire SigmaThree (ODE.LAS (E := Space n))
    (StrictTaylor.EntirePromise k Dynamics) ∧
  StrictTaylor.Both StrictTaylor.Entire PiTwo (ODE.GAS (E := Space n))
    (StrictTaylor.EntirePromise k Dynamics) ∧
  CompleteOn PiThree (LocalNames n k) (IndexTest.Holds (StrictTaylor.Accepts (n := n)) ODE.LS) ∧
  CompleteOn SigmaThree (LocalNames n k) (IndexTest.Holds (StrictTaylor.Accepts (n := n)) ODE.LAS)

theorem analytic (hs : Family n d k) (ha : StrongPolynomial n d k K) (hk : 1 < K) :
    Analytic n k := by
  have hl : CompleteOn SigmaThree (Names n k) (Taylor.Holds (n := n) ODE.LAS) :=
    Gaussian.classify (d := d) (Taylor.upper _).2.1 ha.2.1.2 (fun _ h => h.1.1)
      (fun h t => ⟨t.jet _ h.2,restricted_dynamics hk (t.growth _ h.1.2)⟩) (fun t => t.las)
  have hg : CompleteOn PiTwo (Names n k) (Taylor.Holds (n := n) ODE.GAS) :=
    Gaussian.classify (d := d) (Taylor.upper _).2.2 ha.2.2.2 (fun _ h => h.1.1)
      (fun h t => ⟨t.jet _ h.2,restricted_dynamics hk (t.growth _ h.1.2)⟩) (fun t => t.gas)
  obtain ⟨s,l,g⟩ := StrictTaylor.entire_upper n
  exact ⟨StrictTaylor.entire_transfer s hs.names.2,StrictTaylor.entire_transfer l hl.2,
    StrictTaylor.entire_transfer g hg.2,
    local_transfer hs.names.2 (StrictTaylor.local_upper _).1 StrictTaylor.Accepts.ls,
    local_transfer hl.2 (StrictTaylor.local_upper _).2 StrictTaylor.Accepts.las⟩

end Stability.Isolation
