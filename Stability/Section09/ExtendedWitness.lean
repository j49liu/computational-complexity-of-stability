import Stability.Section09.Extended

/-! # Assembling the two bounded primitives at a missing integer -/
noncomputable section
namespace Stability.Reward
open Filter Topology Rates.Universal
namespace Tests.Data
variable {N H : ℕ} (D : Data N H)

variable {M : ℚ} {K : ℕ → ℕ} {L : ℕ}

def factor (M : ℚ) : ℚ := (1 + M + 6)⁻¹

theorem factor_pos (hM : 1 ≤ M) : 0 < factor M := inv_pos.mpr (by linarith)

theorem factor_le (hM : 1 ≤ M) : factor M ≤ 1 :=
  inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + M + 6)

def gain (M : ℚ) (K : ℕ → ℕ) (L e : ℕ) (b : ℝ) :=
  (factor M : ℝ) / (4 * (K e + 2 : ℝ)) * b^L

theorem gain_pos (hM : 1 ≤ M) (K : ℕ → ℕ) (L e : ℕ) {b : ℝ} (hb : 0 < b) :
    0 < gain M K L e b := by
  have hf : 0 < (factor M : ℝ) := by exact_mod_cast factor_pos hM
  unfold gain
  positivity

theorem enlarged (hw : D.Witnesses M K L) {e j : ℕ} (hj : ¬U e j) :
    ∃ (x : ℝ → Vec (Extra N)) (A : ℝ → Vec (Out H)), ∀ t,
      HasDerivAt x (D.dynamics e (j+1) (x t)) t ∧
      size (x t) ≤ (M:ℝ)+6 ∧
      HasDerivAt A (D.output ((1/2:ℝ)^(j+1)) (x t)) t ∧
      Real.sqrt (size (A t)) ≤ (K e + 2 : ℝ) * 2 ^ (L*(j+1)) := by
  obtain ⟨x,A,hx,_,ha⟩ := hw e j hj
  obtain ⟨P,hP⟩ := Select.orbit_primitive (j+1)
  refine ⟨fun t => cat (x t) (Select.orbit (j+1) t),fun t => cat (A t) (P t),fun t => ?_⟩
  rw [dynamics,output,fst_cat,snd_cat,size_cat,size_cat]
  refine ⟨cat_deriv (hx t) (Select.orbit_deriv _ _),
    add_le_add (ha t).1 (Select.orbit_bound _ _),
    cat_deriv (ha t).2.2 ?_,?_⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using (hP t).2
  · rw [add_mul,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    have h₁ : size (A t) ≤ ((K e:ℝ)*2^(L*(j+1)))^2 := (Real.sqrt_le_iff.mp (ha t).2.1).2
    have h₂ : 4 ≤ (2 * (2:ℝ)^(L*(j+1)))^2 :=
      le_trans (by norm_num : (4:ℝ) ≤ 2^2) (pow_le_pow_left₀ (by norm_num)
        (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))) 2)
    apply (add_le_add h₁ ((hP t).1.trans h₂)).trans
    rw [add_sq]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem scaled (hM : 1 ≤ M) {e j : ℕ} {z : Vec (Out H)}
    (hz : Real.sqrt (size z) ≤ (K e + 2 : ℝ) * 2 ^ (L*(j+1))) :
    size (gain M K L e ((1/2:ℝ)^(j+1)) • z) ≤ ((factor M : ℝ)/4)^2 := by
  have hp := gain_pos hM K L e (by positivity : 0 < (1/2:ℝ)^(j+1))
  have h := mul_le_mul_of_nonneg_left hz hp.le
  have he : gain M K L e ((1/2:ℝ)^(j+1)) * ((K e+2:ℝ)*2^(L*(j+1))) =
      (factor M:ℝ)/4 := by
    unfold gain
    rw [one_div,← pow_mul,mul_comm (j+1) L,inv_pow]
    field_simp
  rw [he] at h
  rw [size_smul]
  simpa only [mul_pow,Real.sq_sqrt (size_nonneg _)] using
    pow_le_pow_left₀ (mul_nonneg hp.le (Real.sqrt_nonneg _)) h 2

end Tests.Data
end Stability.Reward
