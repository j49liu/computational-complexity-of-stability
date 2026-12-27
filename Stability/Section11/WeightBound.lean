import Stability.Section02.Polynomial

/-! A primitive recursive majorant for the coefficient list multiplied
by an exponential. No comparison between real numbers is needed. -/
noncomputable section
namespace Stability.ExpList
open Plane Pad Power Euler Scalar Numeric Rates

private def cost (q : QCode) := q.1 + q.2.1

private theorem cost_pr : Primrec cost :=
  Primrec.nat_add.comp .fst (Primrec.fst.comp .snd)

private theorem cost_le (q : QCode) : |val q| ≤ (cost q : ℝ) := by
  unfold val cost
  push_cast
  rw [abs_div,abs_of_pos (by positivity : 0 < (q.2.2:ℝ)+1)]
  refine (div_le_self (abs_nonneg _) (by simp)).trans ?_
  exact abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) q.2.1)],
    by linarith [(Nat.cast_nonneg (α := ℝ) q.1)]⟩

private def magnitude {n : ℕ} (v : VectorCode n) := ∑ i, cost (column v i)

private theorem magnitude_pr (n : ℕ) : Primrec (magnitude (n := n)) := by
  suffices ∀ s : Finset (Fin (n+2)), Primrec (fun v : VectorCode n =>
      ∑ i ∈ s, cost (column v i)) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Primrec.const (α := VectorCode n) (0:ℕ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Primrec.nat_add.comp (cost_pr.comp (Primrec.fin_app.comp (column_pr n) (.const i))) ih

private theorem magnitude_le {n : ℕ} (v : VectorCode n) : ‖Power.read v‖ ≤ (magnitude v : ℝ) := by
  rw [← (sep n).symm.norm_map (Power.read v)]
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro i
  rw [column_eq,Real.norm_eq_abs]
  refine (cost_le _).trans ?_
  exact_mod_cast Finset.single_le_sum (f := fun j => cost (column v j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

def mass {n : ℕ} (l : Poly.Table n) (R : ℕ) : ℕ :=
  l.foldr (fun p b => R ^ degree p.1 * magnitude p.2 * 3^R + b) 0

theorem mass_pr (n : ℕ) : Primrec₂ (mass (n := n)) := by
  change Primrec (fun z : Poly.Table n × ℕ => mass z.1 z.2)
  refine Primrec.list_foldr (h := fun (z : Poly.Table n × ℕ) (p : (Multi n × VectorCode n) × ℕ) =>
    z.2 ^ degree p.1.1 * magnitude p.1.2 * 3^z.2 + p.2) .fst (.const 0) ?_
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (Net.Series.pow_pr.comp (Primrec.snd.comp .fst)
      ((degree_pr n).comp (Primrec.fst.comp (Primrec.fst.comp .snd))))
      ((magnitude_pr n).comp (Primrec.snd.comp (Primrec.fst.comp .snd))))
    (Net.Series.pow_pr.comp (.const 3) (Primrec.snd.comp .fst)))
    (Primrec.snd.comp .snd)).to₂

theorem mass_nil (n R : ℕ) : mass ([] : Poly.Table n) R = 0 := rfl

theorem mass_cons {n : ℕ} (p : Multi n × VectorCode n) (l : Poly.Table n) (R : ℕ) :
    (R:ℝ)^degree p.1 * ‖Power.read p.2‖ * Real.exp R + ↑(mass l R) ≤ ↑(mass (p::l) R) := by
  have he : Real.exp (R:ℝ) ≤ (3:ℝ)^R := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le R
  change _ ≤ ((R ^ degree p.1 * magnitude p.2 * 3^R + mass l R : ℕ) : ℝ)
  push_cast
  exact add_le_add_left (mul_le_mul (mul_le_mul_of_nonneg_left (magnitude_le p.2)
    (by positivity)) he (Real.exp_pos _).le (by positivity)) _

end Stability.ExpList
