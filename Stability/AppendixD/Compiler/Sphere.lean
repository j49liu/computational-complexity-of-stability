import Stability.AppendixD.Compiler.Print

/-!
# Even polynomials on the normalized sphere

The constructors allow a fixed finite expression with arbitrary computable
rational coefficients. An atom of degree 2j in normalized coordinates is a
monomial divided by X^j. All degree bounds are independent of the index.
-/
noncomputable section
namespace Stability.Isolation.Compiler
open Plane Pad Power Scalar Numeric Filter Stability.Isolation.Geometry

abbrev ScalarFamily := ℕ → State → ℝ

def unit (x : State) : State := (Real.sqrt (X x))⁻¹ • x

theorem scaled_monomial (r : ℝ) (x : State) (k : Multi 2) :
    monomial (r • x) k = r^(degree k) * monomial x k := by
  simp only [monomial,degree,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,pow_add]
  ring

theorem unit_monomial {k : Multi 2} {j : ℕ} (hk : degree k = 2*j) (x : State) :
    monomial (unit x) k = monomial x k / X x ^ j := by
  rw [unit,scaled_monomial,hk,inv_pow,pow_mul,Real.sq_sqrt (X_nonneg _),div_eq_inv_mul]

/-- Finite expressions built out of even monomials on the unit sphere.
The value at zero does not matter after multiplication by a positive power
of X. -/
inductive Sphere : ScalarFamily → Prop
  | constant {q : ℕ → QCode} (hq : Computable q) : Sphere (fun e _ => val (q e))
  | mon (k : Multi 2) (j : ℕ) (hk : degree k = 2*j) :
      Sphere (fun _ x => monomial x k / X x ^ j)
  | add {f g} : Sphere f → Sphere g → Sphere (fun e x => f e x + g e x)
  | sub {f g} : Sphere f → Sphere g → Sphere (fun e x => f e x - g e x)
  | mul {f g} : Sphere f → Sphere g → Sphere (fun e x => f e x * g e x)
  | congr {f g} : Sphere f → (∀ e x, x ≠ 0 → f e x = g e x) → Sphere g

namespace Sphere

variable {f g : ScalarFamily}

theorem normalized (k : Multi 2) (hk : Even (degree k)) :
    Sphere (fun _ x => monomial (unit x) k) := by
  obtain ⟨j,hj⟩ := hk
  rw [← two_mul] at hj
  exact (mon k j hj).congr (fun _ x _ => (unit_monomial hj x).symm)

theorem rat (r : ℚ) : Sphere (fun _ _ => (r:ℝ)) := by
  obtain ⟨q,hq⟩ := Pulses.Word.Coding.rational r
  exact (constant (.const q)).congr (fun _ _ _ => hq)

theorem zero : Sphere (fun _ _ => 0) := by simpa using rat 0
theorem one : Sphere (fun _ _ => 1) := by simpa using rat 1

theorem pow (h : Sphere f) (n : ℕ) : Sphere (fun e x => f e x^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => exact (ih.mul h).congr fun _ _ _ => (pow_succ _ _).symm

theorem ratio : Sphere (fun _ => a) := by
  have h := (mon ((2,0),0) 1 (by simp [degree])).add (mon ((0,2),0) 1 (by simp [degree]))
  exact h.congr (fun _ _ _ => by simp [a,Z,monomial,add_div])

theorem parameter {c : ℕ → QCode} (hc : Computable c) :
    Sphere (fun e => s (val (c e))) :=
  ((constant hc).mul ((((rat 2).mul ratio).sub one).pow 2)).congr
    (fun _ _ _ => by simp [s])

theorem scale (h : Sphere f) {r : ℝ} (hr : r ≠ 0) (e : ℕ) {x : State} (hx : x ≠ 0) :
    f e (r • x) = f e x := by
  induction h with
  | constant _ => rfl
  | mon k j hk =>
    dsimp only
    rw [scaled_monomial,hk,pow_mul,X_smul,mul_pow,mul_div_mul_left _ _ (by positivity)]
  | add _ _ ih jh => simp only [ih,jh]
  | sub _ _ ih jh => simp only [ih,jh]
  | mul _ _ ih jh => simp only [ih,jh]
  | congr _ he ih => rw [← he _ _ (smul_ne_zero hr hx),← he _ _ hx,ih]

/-- A single power works for all input indices. Larger powers work as well. -/
theorem clear (h : Sphere f) :
    ∀ᶠ ℓ : ℕ in atTop, Printable (fun e x => X x ^ ℓ * f e x) := by
  induction h with
  | constant hq =>
    exact Eventually.of_forall fun ℓ => (Printable.radius.pow ℓ).mul (.constant hq)
  | mon k j hk =>
    filter_upwards [eventually_gt_atTop j] with ℓ hl
    refine ((Printable.radius.pow (ℓ-j)).mul (.mon k)).congr (fun e x => ?_)
    by_cases hx : x = 0
    · subst x
      simp [zero_pow (show ℓ-j ≠ 0 by omega),zero_pow (show ℓ ≠ 0 by omega)]
    rw [show X x ^ ℓ = X x ^ (ℓ-j) * X x ^ j by
      rw [← pow_add,Nat.sub_add_cancel hl.le],mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ (X_pos hx).ne')]
  | add _ _ ih jh =>
    filter_upwards [ih,jh] with ℓ a b
    exact (a.add b).congr fun _ _ => (mul_add _ _ _).symm
  | sub _ _ ih jh =>
    filter_upwards [ih,jh] with ℓ a b
    exact (a.sub b).congr fun _ _ => (mul_sub _ _ _).symm
  | mul _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih.exists
    obtain ⟨j,hj⟩ := eventually_atTop.1 jh
    filter_upwards [eventually_ge_atTop (i+j)] with ℓ hl
    refine (hi.mul (hj (ℓ-i) (by omega))).congr fun e x => ?_
    rw [show X x ^ ℓ = X x ^ i * X x ^ (ℓ-i) by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]]
    ring
  | congr _ he ih =>
    filter_upwards [ih,eventually_gt_atTop 0] with ℓ a hl
    refine a.congr fun e x => ?_
    by_cases hx : x = 0
    · simp [hx,zero_pow hl.ne']
    rw [he e x hx]

end Sphere
end Stability.Isolation.Compiler
