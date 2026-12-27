import Stability.Section08.Base

/-! # Homogenization with a polynomial parameter

Multiplying the parameter by the angular speed before homogenizing
keeps the parameter fixed in the ratio coordinates. A strict degree
bound makes both expanded expressions vanish at speed zero. -/
noncomputable section
namespace Stability.Uniform
variable {k D : ℕ} {Q : MvPolynomial (Option (Fin k)) ℤ} {P : MvPolynomial (Fin k) ℤ}

def extended (D : ℕ) (Q : MvPolynomial (Option (Fin k)) ℤ)
    (a e : ℝ) (x : Fin k → ℝ) :=
  ∑ l ∈ Q.support, (Q.coeff l : ℝ) * (∏ i ∈ l.support, (Option.elim i (e*a) x) ^ l i) *
    a^(D - ∑ i ∈ l.support, l i)

theorem extended_ratio (hq : Q.totalDegree ≤ D) {a : ℝ} (ha : 0 < a)
    (e : ℝ) (x : Fin k → ℝ) :
    extended D Q a e x =
      a^D * MvPolynomial.aeval (fun i => Option.elim i e (fun j => x j / a)) Q := by
  have harg : (fun i => Option.elim i e (fun j => x j / a)) =
      (fun i => Option.elim i (e*a) x / a) := by
    funext i
    cases i with
    | none => exact (mul_div_cancel_right₀ e ha.ne').symm
    | some j => rfl
  rw [harg, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h : (∑ i ∈ l.support, l i) ≤ D := (MvPolynomial.le_totalDegree hl).trans hq
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, algebraMap_int_eq]
  rw [show a^D = a^(D - ∑ i ∈ l.support, l i) * a^(∑ i ∈ l.support, l i)
    by rw [← pow_add, Nat.sub_add_cancel h]]
  field_simp
  exact mul_comm _ _

theorem extended_eq {e : ℕ} (hq : Q.totalDegree < D) (hp : P.totalDegree < D)
    (he : ∀ x : Fin k → ℝ, MvPolynomial.aeval (fun a => Option.elim a (e : ℝ) x) Q =
      MvPolynomial.aeval x P) {a : ℝ} (ha : 0 ≤ a) (x : Fin k → ℝ) :
    extended D Q a (e : ℝ) x = homogeneousValue D P a x := by
  rcases ha.eq_or_lt with h | h
  · subst a
    refine Eq.trans (Finset.sum_eq_zero fun l hl => ?_)
      (Finset.sum_eq_zero fun l hl => ?_).symm
    · have hd : (∑ i ∈ l.support, l i) < D := (MvPolynomial.le_totalDegree hl).trans_lt hq
      rw [zero_pow (Nat.sub_pos_of_lt hd).ne', mul_zero]
    · have hd : (∑ i ∈ l.support, l i) < D := (MvPolynomial.le_totalDegree hl).trans_lt hp
      rw [zero_pow (Nat.sub_pos_of_lt hd).ne', mul_zero]
  · rw [extended_ratio hq.le h, homogeneousValue_eq hp.le h, he]

end Stability.Uniform
