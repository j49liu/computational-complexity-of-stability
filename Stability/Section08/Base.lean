import Stability.Section08.Test
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The base equations of Lemma 8.3 in auxiliary time

The homogenized value is a finite sum even at zero angular speed.
The energy is the squared Euclidean norm in the real coordinates. -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

def homogeneousValue (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (a : ℝ) (x : Fin k → ℝ) :=
  ∑ l ∈ P.support, (P.coeff l : ℝ) * (∏ i ∈ l.support, x i ^ l i) *
    a^(D - ∑ i ∈ l.support, l i)

theorem homogeneousValue_eq (hp : P.totalDegree ≤ D) {a : ℝ} (ha : 0 < a) (x : Fin k → ℝ) :
    homogeneousValue D P a x = a^D * MvPolynomial.aeval (fun i => x i/a) P := by
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  have h : (∑ i ∈ l.support, l i) ≤ D := (MvPolynomial.le_totalDegree hl).trans hp
  simp only [div_pow,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,algebraMap_int_eq]
  rw [show a^D = a^(D - ∑ i ∈ l.support, l i) * a^(∑ i ∈ l.support, l i)
    by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp
  exact mul_comm _ _

def gridValue (P : MvPolynomial (Fin k) ℤ) (m : Fin k → ℕ) :=
  MvPolynomial.eval (fun i => (m i : ℤ)) P

theorem gridValue_cast (m : Fin k → ℕ) :
    MvPolynomial.aeval (fun i => (m i : ℝ)) P = (gridValue P m : ℝ) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [gridValue]
  | add P Q h g => simp [gridValue] at *; rw [h,g]
  | mul_X P i h => simp [gridValue] at *; exact Or.inl h

abbrev Base (k : ℕ) := ℂ × (Fin k → ℂ) × (Fin k → ℝ) × ℝ

namespace Base
variable (x : Base k)

def alpha := ‖x.1‖^2
def X (i : Fin k) := ‖x.2.1 i‖^2
def B := (∑ i, x.2.2.1 i ^ 2) + x.2.2.2 ^ 2
def energy := alpha x + (∑ i, X x i) + B x
def freq (i : Fin k) := X x i / alpha x
def input (i : Fin k) := ((star (x.2.1 i))^2 / (1 - x.1^2/2)).re
def output (D : ℕ) (x : Base k) := (alpha x)^(2*D) * B x * x.2.2.2^2
def force (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Base k) (i : Fin k) :=
  (alpha x)^(2*D) * (input x i - B x) - 16 * (homogeneousValue D P (alpha x) (X x))^2
def dot (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Base k) :=
  ∑ j, x.2.2.1 j * force D P x j

def spin (z : ℂ) := Complex.I * (‖z‖^2 : ℝ) * z

def field (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Base k) : Base k :=
  (spin x.1,fun i => spin (x.2.1 i),
    fun i => B x * x.2.2.2 * force D P x i - x.2.2.1 i * x.2.2.2 * dot D P x,
    -x.2.2.2^2 * dot D P x)

def Orbit (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (v : ℝ → Base k) :=
  ∀ t, HasDerivAt v (field D P (v t)) t

theorem B_nonneg : 0 ≤ B x := by unfold B; positivity
theorem alpha_nonneg : 0 ≤ alpha x := sq_nonneg _
theorem X_nonneg (i : Fin k) : 0 ≤ X x i := sq_nonneg _

theorem pieces (h : energy x ≤ 1) :
    alpha x ≤ 1 ∧ B x ≤ 1 ∧ ∀ i, X x i ≤ 1 := by
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => X_nonneg x i)
  unfold energy at h
  have ha := alpha_nonneg x
  have hb := B_nonneg x
  refine ⟨by linarith,by linarith,fun i => ?_⟩
  exact (Finset.single_le_sum (f := X x) (fun j _ => X_nonneg x j)
    (Finset.mem_univ i)).trans (by linarith)

end Base
end Stability.Uniform
