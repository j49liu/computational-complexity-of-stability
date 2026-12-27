import Stability.Section02.LocalOracle
import Stability.Section02.LocalGerm
import Stability.Section02.Tests

/-! # The two local upper bounds of Theorem 2.1

Two accepted realizations may be unrelated outside the convergence
cube. LS and LAS are evaluated on the original fields and are independent
of the realization, even with no hypotheses outside that cube. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Euler Scalar Rates
variable {n e : ℕ} {F G : Space n → Space n}

def Accepts (e : ℕ) (F : Space n → Space n) :=
  F 0 = 0 ∧ ∃ A, Name (decoder n) e A F

def Domain (n e : ℕ) := ∃ F, Accepts (n := n) e F

def Holds (P : (Space n → Space n) → Prop) (e : ℕ) := ∃ F, Accepts e F ∧ P F

theorem Accepts.agree (h : Accepts e F) (h' : Accepts e G) :
    ∀ x, ‖x‖ < radius e → F x = G x := by
  obtain ⟨A,hA⟩ := h.2
  obtain ⟨B,hB⟩ := h'.2
  have he : A = B := by
    funext k
    obtain ⟨v,hv⟩ := hA.get k
    exact (hA.exactCoeff _ _ hv).symm.trans (hB.exactCoeff _ _ hv)
  subst B
  exact fun x hx => (hA.represents x hx).unique (hB.represents x hx)

theorem Accepts.lip (h : Accepts e F) : LocallyLipschitz (extension e F) := by
  obtain ⟨_,hA⟩ := h.2
  obtain ⟨_,hl⟩ := hA.lipschitz
  exact hl.locallyLipschitz

theorem Accepts.stability (h : Accepts e F) (h' : Accepts e G) :
    (ODE.LS (extension e F) ↔ ODE.LS G) ∧ (ODE.LAS (extension e F) ↔ ODE.LAS G) :=
  LocalTaylor.stability h.lip (scale_pos e) fun x hx =>
    (extension_eq hx.le).trans (h.agree h' x (hx.trans (scale_lt e)))

theorem Accepts.holds (h : Accepts e F) :
    (Holds (n := n) ODE.LS e ↔ ODE.LS (extension e F)) ∧
    (Holds (n := n) ODE.LAS e ↔ ODE.LAS (extension e F)) := by
  constructor
  · exact ⟨fun ⟨_,hg,hp⟩ => (h.stability hg).1.mpr hp,
      fun hp => ⟨_,h,(h.stability h).1.mp hp⟩⟩
  exact ⟨fun ⟨_,hg,hp⟩ => (h.stability hg).2.mpr hp,
    fun hp => ⟨_,h,(h.stability h).2.mp hp⟩⟩

theorem Accepts.ls (h : Accepts e F) : Holds (n := n) ODE.LS e ↔ ODE.LS F :=
  h.holds.1.trans (h.stability h).1

theorem Accepts.las (h : Accepts e F) : Holds (n := n) ODE.LAS e ↔ ODE.LAS F :=
  h.holds.2.trans (h.stability h).2

theorem upper (n : ℕ) :
    Upper PiThree (Domain n) (Holds (n := n) ODE.LS) ∧
    Upper SigmaThree (Domain n) (Holds (n := n) ODE.LAS) := by
  classical
  have hex (e : ℕ) : ∃ F, Domain n e → Accepts (n := n) e F := by
    by_cases h : Domain n e
    · obtain ⟨F,hF⟩ := h
      exact ⟨F,fun _ => hF⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose X hx using hex
  obtain ⟨r,hr⟩ := routines (decoder n)
  have hv (e : ℕ) (he : Domain n e) : Valid (grid n) r e (extension e (X e)) := by
    obtain ⟨_,hA⟩ := (hx e he).2
    exact hr _ _ _ hA
  have hz (e : ℕ) (he : Domain n e) : extension e (X e) 0 = 0 := by
    rw [extension_eq (by simpa using (scale_pos e).le),(hx e he).1]
  obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩,_⟩ :=
    ode_upper (X := fun e => extension e (X e)) (fun e he => (hx e he).lip) hz hv
  exact ⟨⟨A,hA,fun e he => (ha e he).trans (hx e he).holds.1.symm⟩,
    ⟨B,hB,fun e he => (hb e he).trans (hx e he).holds.2.symm⟩⟩

end Stability.LocalTaylor
