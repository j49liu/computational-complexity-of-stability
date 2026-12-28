import Stability.AppendixD.Geometry.Basic
import Stability.Section03.LSFlat

/-!
# Sparse rational lists for pairs of rotating coordinates

A scalar expression is a finite sum of monomials. Each coefficient can
be any computable sequence of rational codes. This permits a computable
choice of the dyadic parameter as well as the original index.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Plane Pad Power Euler Scalar Numeric Radial Stability.Isolation.Geometry
open scoped ContDiff

inductive Printable : (ℕ → State → ℝ) → Prop
  | term (k : Multi 2) {q : ℕ → QCode} (hq : Computable q) :
      Printable (fun e x => monomial x k * val (q e))
  | add {f g} : Printable f → Printable g → Printable (fun e x => f e x + g e x)

def Lists (F : ℕ → State → State) :=
  ∃ l : ℕ → Poly.Table 2, Computable l ∧ ∀ e x, Poly.eval (l e) x = F e x

namespace Lists

variable {F G : ℕ → State → State}

theorem add (h : Lists F) (g : Lists G) : Lists (fun e x => F e x + G e x) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := g
  exact ⟨_,Computable.list_append.comp ha hb,fun e x => by
    dsimp only
    rw [← he,← hf]
    simp [Poly.eval]⟩

theorem encode (h : Lists F) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.field 2 (g e) = F e := by
  obtain ⟨l,hl,he⟩ := h
  exact ⟨_,(Poly.encode_pr 2).to_comp.comp hl,fun e => by
    rw [Poly.field,Poly.decode_encode]; exact funext (he e)⟩

theorem smooth (h : Lists F) (e : ℕ) : ContDiff ℝ ∞ (F e) := by
  obtain ⟨l,_,he⟩ := h
  rw [← show Poly.eval (l e) = F e from funext (he e)]
  exact Gaussian.smooth_list _

end Lists

namespace Printable

variable {f g : ℕ → State → ℝ}

theorem congr (h : Printable f) (he : ∀ e x, f e x = g e x) : Printable g :=
  (show f = g from funext fun e => funext (he e)) ▸ h

theorem constant {q : ℕ → QCode} (hq : Computable q) :
    Printable (fun e _ => val (q e)) :=
  (term 0 hq).congr fun _ _ => by simp [monomial]

theorem rat (r : ℚ) : Printable (fun _ _ => (r:ℝ)) := by
  obtain ⟨q,hq⟩ := Pulses.Word.Coding.rational r
  exact (constant (.const q)).congr (fun _ _ => hq)

theorem zero : Printable (fun _ _ => 0) := by simpa using rat 0
theorem one : Printable (fun _ _ => 1) := by simpa using rat 1

theorem mon (k : Multi 2) : Printable (fun _ x => monomial x k) :=
  (term k (.const (natQ 1))).congr fun _ _ => by simp

theorem z₁ : Printable (fun _ x => x.1 0) :=
  (mon ((1,0),0)).congr fun _ _ => by simp [monomial]

theorem z₂ : Printable (fun _ x => x.1 1) :=
  (mon ((0,1),0)).congr fun _ _ => by simp [monomial]

theorem w₁ : Printable (fun _ x => x.2 0) :=
  (mon ((0,0),![1,0])).congr fun _ _ => by simp [monomial,Fin.prod_univ_two]

theorem w₂ : Printable (fun _ x => x.2 1) :=
  (mon ((0,0),![0,1])).congr fun _ _ => by simp [monomial,Fin.prod_univ_two]

theorem mul (h : Printable f) (h' : Printable g) :
    Printable (fun e x => f e x * g e x) := by
  induction h with
  | add _ _ ih jh => exact (ih.add jh).congr fun _ _ => (add_mul _ _ _).symm
  | term k hk =>
    induction h' with
    | add _ _ ih jh => exact (ih.add jh).congr fun _ _ => (mul_add _ _ _).symm
    | term l hl =>
      exact (term (k+l) (mulQ_pr.to_comp.comp hk hl)).congr fun _ _ => by
        simp [monomial,Fin.prod_univ_two,pow_add]
        ring

theorem neg (h : Printable f) : Printable (fun e x => -f e x) :=
  ((rat (-1)).mul h).congr fun _ _ => by simp

theorem sub (h : Printable f) (h' : Printable g) : Printable (fun e x => f e x - g e x) :=
  (h.add h'.neg).congr fun _ _ => (sub_eq_add_neg _ _).symm

theorem half (h : Printable f) : Printable (fun e x => f e x/2) :=
  (h.mul (rat (1/2))).congr fun _ _ => by push_cast; ring

theorem pow (h : Printable f) (n : ℕ) : Printable (fun e x => f e x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => exact (ih.mul h).congr fun _ _ => (pow_succ _ _).symm

theorem zSq : Printable (fun _ => Z) := (z₁.pow 2).add (z₂.pow 2)
theorem wSq : Printable (fun _ => W) := (w₁.pow 2).add (w₂.pow 2)
theorem radius : Printable (fun _ => X) := zSq.add wSq

theorem vector (h : Printable f) (v : VectorCode 2) :
    Lists (fun e x => f e x • Power.read v) := by
  induction h with
  | add _ _ ih jh => simpa only [add_smul] using ih.add jh
  | term k hq =>
    refine ⟨_,Computable.list_cons.comp ((Computable.const k).pair
      ((Template.weighted_pr 2).to_comp.comp hq (.const v))) (.const []),?_⟩
    intro e x
    simp [Poly.eval,mul_smul]

theorem rotation {A B C : ℕ → State → ℝ}
    (ha : Printable A) (hb : Printable B) (hc : Printable C) :
    Lists (fun e x => rotate (A e x) (B e x) (C e x) x) := by
  have h₁ := ((ha.mul z₁).sub (hb.mul z₂)).vector (Pulses.Word.Coding.vector 1 0 0 0)
  have h₂ := ((ha.mul z₂).add (hb.mul z₁)).vector (Pulses.Word.Coding.vector 0 1 0 0)
  have h₃ := ((ha.mul w₁).sub (hc.mul w₂)).vector (Pulses.Word.Coding.vector 0 0 1 0)
  have h₄ := ((ha.mul w₂).add (hc.mul w₁)).vector (Pulses.Word.Coding.vector 0 0 0 1)
  obtain ⟨l,hl,he⟩ := ((h₁.add h₂).add h₃).add h₄
  refine ⟨_,hl,fun e x => ?_⟩
  rw [he]
  apply Pulses.Word.Coding.coords_injective
  simp [Pulses.Word.Coding.coords,Pulses.Word.Coding.vector,Power.read,
    -Encodable.encode_prod_val,rotate,rotor]

end Printable
end Stability.Isolation.Compiler
