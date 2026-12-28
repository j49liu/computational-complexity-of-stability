import Stability.AppendixD.Compiler.Cleared

/-!
# Clearing the two angular denominators

The mask is the product of the two fractions of squared radius.
A representation with exponent k agrees with mask^k times the angular
expression whenever both radii are positive. We can raise k arbitrarily
and ensure that the representation vanishes on the two axes.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Scalar Numeric Stability.Isolation.Geometry Real Filter

abbrev Angular := ℕ → ℝ → ℝ → ℝ → ℝ

def mask (x : State) := a x * (1-a x)
def doubledPoint (z w t u : ℝ) := point z w (t/2) (u/2)

theorem mask_sphere : Sphere (fun _ => mask) := Sphere.ratio.mul (Sphere.one.sub Sphere.ratio)

theorem mask_axis {x : State} (h : Z x = 0 ∨ W x = 0) : mask x = 0 := by
  by_cases hz : Z x = 0
  · simp [mask,a,hz]
  simp [mask,a,X,h.resolve_left hz,div_self hz]

theorem complementary {x : State} (hx : x ≠ 0) : 1 - a x = W x/X x := by
  have hp := X_pos hx
  rw [a]
  field_simp
  unfold X
  ring

theorem mask_pos {x : State} (hz : 0 < Z x) (hw : 0 < W x) : 0 < mask x := by
  have hx : x ≠ 0 := by rintro rfl; simp at hz
  have hp := X_pos hx
  rw [mask,complementary hx,a]
  positivity

theorem mask_lower {x : State} {c : ℝ} (hc : 0 < c) (hs : s c x ≤ c/2) :
    1/8 ≤ mask x := by
  rw [s] at hs
  apply le_of_mul_le_mul_left _ hc
  unfold mask
  linarith

def Represents (c : ℕ → QCode) (k : ℕ) (F : ScalarFamily) (f : Angular) :=
  ∀ e z w t u, 0 < z → 0 < w →
    let x := doubledPoint z w t u
    F e x = mask x^k * f e (s (val (c e)) x) t u

def AngularPoly (c : ℕ → QCode) (f : Angular) :=
  ∃ k F, Sphere F ∧ Represents c k F f

namespace AngularPoly

variable {c : ℕ → QCode} {f g : Angular}

theorem raise (h : AngularPoly c f) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ F, Sphere F ∧ Represents c n F f ∧
      ∀ e x, Z x = 0 ∨ W x = 0 → F e x = 0 := by
  obtain ⟨k,F,hF,hr⟩ := h
  filter_upwards [Filter.eventually_gt_atTop k] with n hn
  refine ⟨_,((mask_sphere.pow (n-k)).mul hF),fun e z w t u hz hw => ?_,fun e x hx => ?_⟩
  · dsimp only
    rw [hr e z w t u hz hw,← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le]
  simp [mask_axis hx,zero_pow (show n-k ≠ 0 by omega)]

theorem congr (h : AngularPoly c f) (he : ∀ e r t u, f e r t u = g e r t u) :
    AngularPoly c g :=
  (show f = g from funext fun e => funext fun r => funext fun t => funext (he e r t)) ▸ h

theorem add (hf : AngularPoly c f) (hg : AngularPoly c g) :
    AngularPoly c (fun e r t u => f e r t u + g e r t u) := by
  obtain ⟨k,⟨F,hF,h₁,_⟩,G,hG,h₂,_⟩ := (hf.raise.and hg.raise).exists
  refine ⟨k,_,hF.add hG,fun e z w t u hz hw => ?_⟩
  dsimp only
  rw [h₁ e z w t u hz hw,h₂ e z w t u hz hw,mul_add]

theorem sub (hf : AngularPoly c f) (hg : AngularPoly c g) :
    AngularPoly c (fun e r t u => f e r t u - g e r t u) := by
  obtain ⟨k,⟨F,hF,h₁,_⟩,G,hG,h₂,_⟩ := (hf.raise.and hg.raise).exists
  refine ⟨k,_,hF.sub hG,fun e z w t u hz hw => ?_⟩
  dsimp only
  rw [h₁ e z w t u hz hw,h₂ e z w t u hz hw,mul_sub]

theorem mul (hf : AngularPoly c f) (hg : AngularPoly c g) :
    AngularPoly c (fun e r t u => f e r t u * g e r t u) := by
  obtain ⟨a,F,hF,h₁⟩ := hf
  obtain ⟨b,G,hG,h₂⟩ := hg
  refine ⟨a+b,_,hF.mul hG,fun e z w t u hz hw => ?_⟩
  dsimp only
  rw [h₁ e z w t u hz hw,h₂ e z w t u hz hw,pow_add,mul_mul_mul_comm]

theorem rat (q : ℚ) : AngularPoly c (fun _ _ _ _ => (q : ℝ)) :=
  ⟨0,_,Sphere.rat q,fun _ _ _ _ _ _ _ => by simp⟩

theorem zero : AngularPoly c (fun _ _ _ _ => 0) := by simpa using rat (c := c) 0
theorem one : AngularPoly c (fun _ _ _ _ => 1) := by simpa using rat (c := c) 1

theorem index : AngularPoly c (fun e _ _ _ => (e : ℝ)) :=
  ⟨0,_,Sphere.constant natQ_pr.to_comp,fun _ _ _ _ _ _ _ => by simp⟩

theorem param (hc : Computable c) : AngularPoly c (fun _ s _ _ => s) :=
  ⟨0,_,Sphere.parameter hc,fun _ _ _ _ _ _ _ => by simp⟩

theorem pow (h : AngularPoly c f) (n : ℕ) :
    AngularPoly c (fun e r t u => f e r t u ^ n) := by
  induction n with
  | zero => simpa using (one (c := c))
  | succ n ih => exact (ih.mul h).congr fun _ _ _ _ => (pow_succ _ _).symm

theorem sum {ι : Type} (I : Finset ι) (d : ι → Angular) (h : ∀ i, AngularPoly c (d i)) :
    AngularPoly c (fun e r t u => ∑ i ∈ I, d i e r t u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (zero (c := c))
  | insert i I hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem prod {ι : Type} (I : Finset ι) (d : ι → Angular) (h : ∀ i, AngularPoly c (d i)) :
    AngularPoly c (fun e r t u => ∏ i ∈ I, d i e r t u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (one (c := c))
  | insert i I hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end AngularPoly
end Stability.Isolation.Compiler
