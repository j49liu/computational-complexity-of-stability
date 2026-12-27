import Stability.Section09.AffineDQL

/-! # Uniform exponential budget for the affine family of Lemma 9.2 -/
noncomputable section
namespace Stability.Reward.Arithmetic
open HGAS
variable {r v : ℕ}

def mass (c : Fin r → ℤ) := ∑ i, (c i).natAbs

theorem mass_cast (c : Fin r → ℤ) : (mass c : ℝ) = ∑ i, |(c i : ℝ)| := by
  rw [mass,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem mass_affine (c a b : Fin r → ℤ) (e n : ℕ) :
    mass (fun i => c i + e * a i + n * b i) ≤ mass c + e * mass a + n * mass b := by
  simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (Int.natAbs_add_le _ _).trans ?_
  gcongr
  · exact (Int.natAbs_add_le _ _).trans (by simp [Int.natAbs_mul])
  · simp [Int.natAbs_mul]

def budget (C J H A e : ℕ) := C * 2 ^ (J * (H + e*A))

theorem budget_primrec (C J H A : ℕ) : Primrec (budget C J H A) := by
  have power : Primrec₂ (fun x y : ℕ => x ^ y) :=
    Primrec₂.unpaired.mp (Primrec.nat_iff.mpr Nat.Primrec.pow)
  exact Primrec.nat_mul.comp (.const C)
    (power.comp (.const 2) (Primrec.nat_mul.comp (.const J)
      (Primrec.nat_add.comp (.const H) (Primrec.nat_mul.comp .id (.const A)))))

theorem budget_exists (c a b : Fin r → ℤ) (M ρ : ℝ) (hρ : 1 < ρ) (D : ℕ) :
    ∃ (K : ℕ → ℕ) (L : ℕ), Primrec K ∧ 1 ≤ L ∧ (∀ e, 1 ≤ K e) ∧
      ∀ e n : ℕ, M * ρ ^ (4 * (D : ℝ) * ∑ i, |((c i + e*a i + n*b i : ℤ) : ℝ)|) ≤
        (K e : ℝ) * 2 ^ (L*n) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max 1 M)
  have hC₁ : 1 ≤ C := by exact_mod_cast ((le_max_left _ _).trans hC.le)
  have hC₂ := (le_max_right _ _).trans hC.le
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (ρ ^ (4 * (D : ℝ))) (by norm_num : 1 < (2 : ℝ))
  refine ⟨budget C J (mass c) (mass a),1+J*mass b,budget_primrec ..,by omega,
    fun e => one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (by decide)),?_⟩
  intro e n
  let s := fun i => (c i + e * a i + n * b i : ℤ)
  let H := J * (mass c + e * mass a)
  have hm : J * mass s ≤ H + (1 + J * mass b)*n := by
    apply (Nat.mul_le_mul_left _ (mass_affine c a b e n)).trans
    unfold H
    nlinarith [Nat.zero_le n]
  rw [← mass_cast s,Real.rpow_mul_natCast (by linarith)]
  have h: (ρ ^ (4 * (D : ℝ))) ^ mass s ≤ (2 : ℝ) ^ (H + (1 + J * mass b)*n) := by
    apply (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) hJ.le _).trans
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hm
  apply (mul_le_mul hC₂ h (by positivity) (by positivity)).trans
  unfold budget H
  rw [pow_add]
  push_cast
  exact le_of_eq (mul_assoc ..).symm

end Stability.Reward.Arithmetic
