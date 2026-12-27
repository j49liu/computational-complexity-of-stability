import Stability.Section09.SelectModes

/-! # An all-real primitive of the extra test with norm at most two -/
noncomputable section
namespace Stability.Reward.Select
open Complex Filter Topology
open scoped ComplexConjugate
open HGAS.Analysis

def anti (n k : ℕ) (t : ℝ) :=
  coefficient 1 1 k * wave (frequency n k) t / ((frequency n k : ℂ) * I)

def centered (n k : ℕ) (t : ℝ) :=
  coefficient 1 1 k * wave (frequency n k) t - if k=n then (1/2:ℂ)^n else 0

theorem centered_self (n : ℕ) (t : ℝ) : centered n n t = 0 := by
  simp [centered,coefficient,wave,realFrequencyExponential,frequency]

theorem centered_le (n k : ℕ) (t : ℝ) : ‖centered n k t‖ ≤ (1/2:ℝ)^k := by
  by_cases h : k = n
  · subst k
    rw [centered_self,norm_zero]
    positivity
  · rw [centered,ite_eq_right h,sub_zero,norm_mul,wave_norm,mul_one,
      coefficient_norm (norm_one) (norm_one)]

theorem anti_derivative (n k : ℕ) (t : ℝ) : HasDerivAt (anti n k) (centered n k t) t := by
  have h := ((wave_derivative (frequency n k) t).const_mul (coefficient 1 1 k)).div_const
    ((frequency n k : ℂ) * I)
  apply h.congr_deriv
  by_cases he : k=n
  · subst k
    rw [centered_self]
    simp [frequency]
  · rw [centered,ite_eq_right he,sub_zero]
    have hne : (frequency n k : ℂ) * I ≠ 0 :=
      mul_ne_zero (ofReal_ne_zero.mpr (sub_ne_zero.mpr (fun eq => he (Nat.cast_injective eq)))) I_ne_zero
    rw [div_eq_iff hne]
    ring

theorem anti_le (n k : ℕ) (t : ℝ) : ‖anti n k t‖ ≤ (1/2:ℝ)^k := by
  by_cases h : k=n
  · subst k
    simp [anti,frequency]
  · have h₀ : 1 ≤ |frequency n k| := by
      have hh := Int.one_le_abs (z := (k : ℤ) - n) (by omega)
      unfold frequency
      exact_mod_cast hh
    rw [anti,norm_div,norm_mul,coefficient_norm norm_one norm_one,wave_norm,mul_one,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
    exact div_le_self (by positivity) h₀

theorem primitive (n : ℕ) :
    ∃ A : ℝ → ℂ, ∀ t, ‖A t‖ ≤ 2 ∧
      HasDerivAt A (ratio 1 1 n t - (1/2:ℂ)^n) t := by
  have hs := summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have ha (t : ℝ) : Summable fun k => ‖anti n k t‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => anti_le n k t) hs
  refine ⟨fun t => ∑' k, anti n k t,fun t => ⟨?_,?_⟩⟩
  · refine (norm_tsum_le_tsum_norm (ha t)).trans ((ha t).tsum_le_tsum
      (fun k => anti_le n k t) hs |>.trans ?_)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  · have hc : HasSum (fun k => centered n k t) (ratio 1 1 n t - (1/2:ℂ)^n) :=
      (expansion norm_one 1 n t).sub (hasSum_ite_eq n ((1/2:ℂ)^n))
    rw [← hc.tsum_eq]
    exact hasDerivAt_tsum hs (anti_derivative n) (centered_le n) (ha 0).of_norm t

end Stability.Reward.Select
