import Stability.Section02.Polynomial
import Stability.Section02.Homogeneous
import Plane.Cofinite

/-! Stability questions on natural-number indices. Each reduction returns a
valid name on both answers. The polynomial-to-Taylor translation preserves
the field itself, including restrictions on its solutions. -/
noncomputable section
namespace Stability
open Plane Pad Power Scalar Rates Rates.Universal

def CompleteOn (C : (ℕ → Prop) → Prop) (D P : ℕ → Prop) :=
  Upper C D P ∧ Hard C D P

theorem Poly.homogeneous_upper (n d : ℕ) :
    Upper SigmaTwo (fun e => Poly.Domain n d e ∧ Homogeneous d (Poly.field n e))
      (fun e => ODE.LS (Poly.field n e)) :=
  homogeneous_taylor_upper (p := Poly.program n) (d := d)
    (fun e _ => ⟨_,Poly.name n e⟩) (fun _ h => h.1.1) (fun _ h => h.2)

namespace Taylor
variable {n d : ℕ}

def Holds (P : (Space n → Space n) → Prop) (e : ℕ) := ∃ F, Accepts e F ∧ P F

theorem holds_iff {e : ℕ} {F : Space n → Space n} (h : Accepts e F)
    (P : (Space n → Space n) → Prop) : Holds P e ↔ P F := by
  constructor
  · rintro ⟨G,hG,hp⟩
    exact hG.unique h ▸ hp
  exact fun hp => ⟨F,h,hp⟩

theorem upper (n : ℕ) :
    Upper PiThree (Domain n) (Holds (n := n) ODE.LS) ∧
    Upper SigmaThree (Domain n) (Holds (n := n) ODE.LAS) ∧
    Upper PiTwo (Domain n) (Holds (n := n) ODE.GAS) := by
  classical
  have hex (e : ℕ) : ∃ F, Domain n e → Accepts (n := n) e F := by
    by_cases h : Domain n e
    · obtain ⟨F,hF⟩ := h
      exact ⟨F,fun _ => hF⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose X hx using hex
  obtain ⟨⟨A,hA,ha⟩,⟨B,hB,hb⟩,_⟩ := Power.upper (D := Domain n) (X := X) (p := decoder n)
    (fun e he => (hx e he).2) (fun e he => (hx e he).1)
  exact ⟨⟨A,hA,fun e he => (ha e he).trans (holds_iff (hx e he) _).symm⟩,
    ⟨B,hB,fun e he => (hb e he).trans (holds_iff (hx e he) _).symm⟩,universal_upper n⟩

theorem gas_complete (n : ℕ) :
    Upper PiTwo (Domain n) (Holds (n := n) ODE.GAS) ∧
    Hard PiTwo (Domain n) (Holds (n := n) ODE.GAS) :=
  Power.gas_complete n

theorem of_polynomial {C : (ℕ → Prop) → Prop} {P : (Space n → Space n) → Prop}
    (h : Hard C (Poly.Domain n d) (fun e => P (Poly.field n e))) :
    Hard C (Domain n) (Holds P) := by
  obtain ⟨f,hf,ht⟩ := Poly.compile n
  intro Q hQ
  obtain ⟨g,hg,h⟩ := h Q hQ
  refine ⟨f ∘ g,hf.to_comp.comp hg,fun e => ?_⟩
  have ha := ht _ (h e).1.1
  exact ⟨⟨_,ha⟩,(h e).2.trans (holds_iff ha P).symm⟩

end Taylor

/-- The j-th row is indexed from zero. Its positive label in the field is j+1. -/
def FiniteRows (e : ℕ) := ∀ j : ℕ, Set.Finite {k | U e (Nat.pair j k)}

theorem finiteRows_complete : Index.Complete PiThree FiniteRows := by
  constructor
  · let R (i k : ℕ) := U i.unpair.1 (Nat.pair i.unpair.2 k)
    have hr : Enumerable R := by
      have hi : Primrec (fun a : ℕ × ℕ => a.1.unpair) := Primrec.unpair.comp .fst
      have he : REPred (fun p : ℕ × ℕ => U p.1 p.2) := Rates.Universal.enumerable
      have h := Partrec.comp he ((Primrec.fst.comp hi).pair
        (Primrec₂.natPair.comp (Primrec.snd.comp hi) .snd)).to_comp
      exact h
    obtain ⟨f,hf,hf'⟩ := universal hr
    refine ⟨_,Index.pre_pi Index.infinite_complete.1 hf.to_comp,fun e => ?_⟩
    simp only [FiniteRows,Index.FiniteSection,← hf',R,Nat.unpair_pair,not_forall]
  intro Q hQ
  obtain ⟨W,hW,hw⟩ := finite_columns hQ
  let A (e k : ℕ) := W e k.unpair.1 k.unpair.2
  have hu : Primrec (fun z : ℕ × ℕ => (z.1,z.2.unpair)) :=
    Primrec.fst.pair (Primrec.unpair.comp .snd)
  have hA : Enumerable A := by
    have h := Partrec.comp hW hu.to_comp
    exact h
  obtain ⟨f,hf,ha⟩ := universal hA
  exact ⟨f,hf.to_comp,fun e => by simp only [FiniteRows,← ha,A,Nat.unpair_pair,hw]⟩

end Stability
