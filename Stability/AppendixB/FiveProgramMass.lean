import Stability.AppendixB.FiveRows
import Stability.AppendixB.Program

/-! # A primitive recursive absolute bound for the five-dimensional series

Completing the square in the exponent gives one geometric majorant for
all degrees. The bound does not depend on the array or the jet order. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Finset

def amplitude (k e n : ℕ) : ℝ :=
  if active k e n then ((2:ℝ)^(n^2))⁻¹ else 0

theorem amp_nonneg (k e n : ℕ) : 0 ≤ amplitude k e n := by
  unfold amplitude
  split <;> positivity

def mass (k e R n : ℕ) : ℝ :=
  amplitude k e n * (2*(R:ℝ))^n * (2*(R:ℝ))^2 * Real.exp ((row n:ℝ)*R)

def bound (R : ℕ) := 2^((4*R+1)^2) * (2*R)^2 * 2

theorem power_pr : Primrec₂ (fun x n : ℕ => x^n) :=
  Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)

theorem bound_pr : Primrec bound :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (power_pr.comp (.const 2)
    (power_pr.comp (Primrec.succ.comp (Primrec.nat_mul.comp (.const 4) .id)) (.const 2)))
    (power_pr.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 2))) (.const 2)

theorem mass_pos (k e R n : ℕ) : 0 ≤ mass k e R n := by
  unfold mass
  have := amp_nonneg k e n
  positivity

theorem mass_bound (k e R n : ℕ) :
    mass k e R n ≤ 2^((4*R+1)^2) * (2*(R:ℝ))^2 * (1/2)^n := by
  by_cases ha : active k e n
  · have hn := row_le (Nat.zero_lt_of_lt (active_pos ha))
    have hx : 2*(R:ℝ) ≤ 2^(2*R) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 2*R)).le
    have he : Real.exp ((row n:ℝ)*R) ≤ 2^(2*(n*R)) := by
      rw [← Nat.cast_mul,pow_mul]
      calc
        _ ≤ Real.exp ((n*R:ℕ):ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right R hn)
        _ = Real.exp 1 ^ (n*R) := by rw [← Real.exp_nat_mul,mul_one]
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_three]) _
    have hs : 2*R*n + 2*(n*R) + n ≤ (4*R+1)^2 + n^2 := by
      nlinarith [sq_nonneg ((n:ℤ) - (4*(R:ℤ)+1))]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
    rw [pow_add,pow_add,pow_add] at hp
    rw [mass,amplitude,ite_eq_left ha]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx n)
        (by positivity)) (by positivity)) he (Real.exp_pos _).le (by positivity)).trans ?_
    rw [← pow_mul,div_pow,one_pow]
    have hu : (2:ℝ)^(2*R*n) * 2^(2*(n*R)) / 2^(n^2) ≤ 2^((4*R+1)^2) / 2^n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact hp
    convert mul_le_mul_of_nonneg_right hu (sq_nonneg (2*(R:ℝ))) using 1 <;> ring
  · simp only [mass,amplitude,ite_eq_right ha,zero_mul]
    positivity

theorem mass_sum (k e R : ℕ) :
    Summable (mass k e R) ∧ (∑' n, mass k e R n) ≤ bound R := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (2^((4*R+1)^2) * (2*(R:ℝ))^2)
  have hs := Summable.of_nonneg_of_le (mass_pos k e R) (mass_bound k e R) h.summable
  refine ⟨hs,(hs.tsum_le_tsum (mass_bound k e R) h.summable).trans_eq ?_⟩
  rw [h.tsum_eq,bound]
  push_cast
  ring

end Stability.Five.Program
