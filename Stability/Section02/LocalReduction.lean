import Stability.Section02.LocalComponents

/-! # Upper bounds on the manuscript's strict componentwise convention

The same pullback of an index test will also cover the scalar-to-plane
embedding. All quantifiers outside a promise remain unrestricted. -/
noncomputable section
namespace Stability.IndexTest
open Plane Scalar Rates

def Closed (C : (ℕ → Prop) → Prop) :=
  ∀ {Q : ℕ → Prop} {f : ℕ → ℕ}, C Q → Primrec f → C (fun e => Q (f e))

theorem sigmaThree : Closed SigmaThree := by
  rintro Q f ⟨R,hR,h⟩ hf
  have hp : Primrec (fun z : ℕ => Nat.pair (f z.unpair.1) z.unpair.2) :=
    Primrec₂.natPair.comp (hf.comp (Primrec.fst.comp .unpair)) (Primrec.snd.comp .unpair)
  exact ⟨_,Index.pre_pi hR hp.to_comp,fun e => by simp only [Nat.unpair_pair,h]⟩

theorem piThree : Closed PiThree := fun h hf => sigmaThree h hf

theorem piTwo : Closed PiTwo := fun h hf => Index.pre_pi h hf.to_comp

theorem sigmaTwo : Closed SigmaTwo :=
  fun h hf => Separation.sigmaTwo_comp h hf.to_comp (fun _ => Iff.rfl)

variable {E G : Type} {p : ℕ → E → Prop} {q : ℕ → G → Prop}
    {P : E → Prop} {Q : G → Prop} {g : E → G}

def Domain (p : ℕ → E → Prop) (e : ℕ) := ∃ F, p e F
def Holds (p : ℕ → E → Prop) (P : E → Prop) (e : ℕ) := ∃ F, p e F ∧ P F

theorem pullback {C : (ℕ → Prop) → Prop} (hc : Closed C)
    (hf : ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e F, p e F → q (f e) (g F))
    (he : ∀ F, Q (g F) ↔ P F)
    (hq : ∀ {e G}, q e G → (Holds q Q e ↔ Q G))
    (hu : Upper C (Domain q) (Holds q Q)) :
    Upper C (Domain p) (Holds p P) := by
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨U,hU,h⟩ := hu
  refine ⟨_,hc hU hf,fun e he' => ?_⟩
  obtain ⟨F,hF⟩ := he'
  constructor
  · intro hv
    have hg := hf' e F hF
    exact ⟨F,hF,(he _).mp ((hq hg).mp ((h _ ⟨_,hg⟩).mp hv))⟩
  rintro ⟨F,hF,hP⟩
  have hg := hf' e F hF
  exact (h _ ⟨_,hg⟩).mpr ((hq hg).mpr ((he _).mpr hP))

end Stability.IndexTest

namespace Stability.StrictTaylor
open Plane Pad Power Scalar Rates IndexTest

theorem local_upper (n : ℕ) :
    Upper PiThree (Domain (Accepts (n := n))) (Holds (Accepts (n := n)) ODE.LS) ∧
    Upper SigmaThree (Domain (Accepts (n := n))) (Holds (Accepts (n := n)) ODE.LAS) := by
  obtain ⟨hl,ha⟩ := LocalTaylor.upper n
  exact ⟨pullback (g := id) piThree (to_local n) (fun _ => Iff.rfl)
      LocalTaylor.Accepts.ls hl,
    pullback (g := id) sigmaThree (to_local n) (fun _ => Iff.rfl)
      LocalTaylor.Accepts.las ha⟩

theorem entire_upper (n : ℕ) :
    Upper PiThree (Domain (Entire (n := n))) (Holds (Entire (n := n)) ODE.LS) ∧
    Upper SigmaThree (Domain (Entire (n := n))) (Holds (Entire (n := n)) ODE.LAS) ∧
    Upper PiTwo (Domain (Entire (n := n))) (Holds (Entire (n := n)) ODE.GAS) := by
  obtain ⟨hl,ha,hg⟩ := Taylor.upper n
  exact ⟨pullback (g := id) piThree (to_entire n) (fun _ => Iff.rfl)
      (fun h => Taylor.holds_iff h ODE.LS) hl,
    pullback (g := id) sigmaThree (to_entire n) (fun _ => Iff.rfl)
      (fun h => Taylor.holds_iff h ODE.LAS) ha,
    pullback (g := id) piTwo (to_entire n) (fun _ => Iff.rfl)
      (fun h => Taylor.holds_iff h ODE.GAS) hg⟩

end Stability.StrictTaylor
