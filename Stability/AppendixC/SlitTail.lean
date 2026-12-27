import Stability.AppendixC.SlitEntire

/-! # Rational tail bounds and the prescribed missing even rows -/

noncomputable section
namespace Stability.Slit.Interpolation
open Finset

theorem tail {a : ℕ → ℚ} (ha : ∀ m, |a m| ≤ cap m) (R M : ℕ) :
    (∑' m, ‖(a (m+M) : ℂ)‖ * (R:ℝ)^(m+M)) ≤ 3^(2*R) / 2^M := by
  let f (m : ℕ) := (2*(R:ℝ))^m / m.factorial / 2^M
  have he : HasSum f (Real.exp (2*(R:ℝ)) / 2^M) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (2*(R:ℝ))).div_const _
  have hs := (summable_nat_add_iff M).mpr he.summable
  have hm (m : ℕ) : ‖(a (m+M) : ℂ)‖ * (R:ℝ)^(m+M) ≤ f (m+M) := by
    apply (majorant ha _ (by positivity)).trans
    have h₂ : (2:ℝ)^M ≤ 2^(m+M) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    unfold f
    rw [mul_pow]
    have hp : (0:ℝ) < (m+M).factorial := by exact_mod_cast Nat.factorial_pos _
    field_simp
    calc
      _ ≤ (R:ℝ)^(m+M) * 2^(m+M) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ (R:ℝ)^(m+M) by positivity]) (by positivity)
  refine (Summable.tsum_le_tsum hm (Summable.of_nonneg_of_le
    (fun _ => by positivity) hm hs) hs).trans ?_
  have h := he.summable.sum_add_tsum_nat_add M
  rw [he.tsum_eq] at h
  have hz : 0 ≤ ∑ m ∈ range M, f m := sum_nonneg (fun m _ => by unfold f; positivity)
  refine le_trans (show (∑' m, f (m+M)) ≤ Real.exp (2*(R:ℝ))/2^M by linarith) ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show 2*(R:ℝ) = ((2*R:ℕ):ℝ)*1 by push_cast; ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

theorem prescribed (E : Set ℕ) (k : ℕ) :
    ∃ (a : ℕ → ℚ) (F : ℂ → ℂ), (∀ m, |a m| ≤ cap m) ∧
      (∀ m ≤ k, a m = 0) ∧ AnalyticOnNhd ℂ F Set.univ ∧
      (∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) ∧
      (∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z)) ∧
      (∀ R M : ℕ, (∑' m, ‖(a (m+M) : ℂ)‖ * (R:ℝ)^(m+M)) ≤ 3^(2*R) / 2^M) ∧
      ∀ j : ℕ, 0 < j →
        (laurent j (1/(1+j)) (fun m => (a m : ℂ)) = 0 ↔
          ∃ m, 0 < m ∧ m ∉ E ∧ j = 2*m) ∧
        (jump j (1/(1+j)) F = 0 ↔ ∃ m, 0 < m ∧ m ∉ E ∧ j = 2*m) := by
  let A : Set ℕ := {j | ¬ ∃ m, 0 < m ∧ m ∉ E ∧ j = 2*m}
  have hA : ∀ N, ∃ j ≥ N, j ∈ A := by
    intro N
    refine ⟨2*N+1,by omega,?_⟩
    rintro ⟨m,_,_,hm⟩
    omega
  obtain ⟨a,F,ha,hk,hF,hb,hs,he⟩ := entire hA k
  refine ⟨a,F,ha,hk,hF,hb,hs,tail ha,fun j hj => ?_⟩
  obtain ⟨hl,hj'⟩ := he j hj
  exact ⟨not_iff_not.mp hl,not_iff_not.mp hj'⟩

end Stability.Slit.Interpolation

