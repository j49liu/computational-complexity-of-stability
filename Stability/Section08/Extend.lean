import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Odd homogeneous extensions from the sphere

The parameter occupies the coordinate indexed by none. Only the
other coordinates scale, so a monomial's spatial degree determines
whether it contributes to the odd part. -/
noncomputable section
namespace Stability.Uniform

variable {n : ℕ}

def eval (e : ℕ) (x : Fin n → ℝ) : MvPolynomial (Option (Fin n)) ℚ →ₐ[ℚ] ℝ :=
  MvPolynomial.aeval (fun a => Option.elim a (e : ℝ) x)

private def spatial (l : Option (Fin n) →₀ ℕ) := ∑ i, l (some i)

private theorem spatial_le {p : MvPolynomial (Option (Fin n)) ℚ}
    {l : Option (Fin n) →₀ ℕ} (hl : l ∈ p.support) :
    spatial l ≤ p.totalDegree := by
  refine le_trans ?_ (MvPolynomial.le_totalDegree hl)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
  exact Nat.le_add_left _ _

private theorem scale_monomial (e : ℕ) (c : ℝ) (x : Fin n → ℝ)
    (l : Option (Fin n) →₀ ℕ) (a : ℚ) :
    eval e (c • x) (MvPolynomial.monomial l a) =
      c ^ spatial l * eval e x (MvPolynomial.monomial l a) := by
  simp only [eval, MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option, Fintype.prod_option]
  simp only [Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, spatial]
  ring

private def radiusPoly (n : ℕ) : MvPolynomial (Option (Fin n)) ℚ :=
  ∑ i : Fin n, MvPolynomial.X (some i) ^ 2

private theorem eval_radius (e : ℕ) (x : Fin n → ℝ) :
    eval e x (radiusPoly n) = ∑ i, x i ^ 2 := by
  simp [eval, radiusPoly]

private theorem scale_radius (e : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    eval e (c • x) (radiusPoly n) = c ^ 2 * eval e x (radiusPoly n) := by
  simp only [eval_radius, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem extend_odd (p : MvPolynomial (Option (Fin n)) ℚ)
    (d : ℕ) (hp : p.totalDegree ≤ d) (hd : Odd d) :
    ∃ q : MvPolynomial (Option (Fin n)) ℚ,
      (∀ e (c : ℝ) x, eval e (c • x) q = c^d * eval e x q) ∧
      (∀ e x, (∑ i, x i ^ 2) = 1 → eval e x q = (eval e x p - eval e (-x) p)/2) := by
  classical
  let m (l : Option (Fin n) →₀ ℕ) := MvPolynomial.monomial l (p.coeff l)
  let q (l : Option (Fin n) →₀ ℕ) :=
    if Odd (spatial l) then m l * radiusPoly n ^ ((d - spatial l) / 2) else 0
  have scale (e : ℕ) (c : ℝ) (x : Fin n → ℝ) (l : Option (Fin n) →₀ ℕ) :
      eval e (c • x) (m l) = c ^ spatial l * eval e x (m l) :=
    scale_monomial e c x l (p.coeff l)
  refine ⟨∑ l ∈ p.support, q l, ?_, ?_⟩
  · intro e c x
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    by_cases ho : Odd (spatial l)
    · have hle := (spatial_le hl).trans hp
      have hpow : c ^ d = c ^ spatial l * (c ^ 2) ^ ((d - spatial l) / 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        rw [Nat.odd_iff] at hd ho
        omega
      rw [show q l = _ from ite_eq_left ho, map_mul, map_mul, map_pow, map_pow, scale,
        scale_radius, mul_pow, hpow]
      ring
    · simp [q, ho]
  · intro e x hx
    have hs (y : Fin n → ℝ) : eval e y p = ∑ l ∈ p.support, eval e y (m l) :=
      (congrArg (eval e y) p.as_sum).trans (map_sum _ _ _)
    rw [map_sum, hs x, hs (-x), ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hneg : eval e (-x) (m l) = (-1 : ℝ) ^ spatial l * eval e x (m l) := by
      simpa using scale e (-1) x l
    rw [hneg]
    by_cases ho : Odd (spatial l)
    · rw [show q l = _ from ite_eq_left ho, map_mul, map_pow, eval_radius, hx,
        one_pow, ho.neg_one_pow]
      ring
    · have he := Nat.not_odd_iff_even.mp ho
      simp [q, ho, he.neg_one_pow]

end Stability.Uniform
