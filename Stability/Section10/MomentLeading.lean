import Stability.Section10.EuclideanGrowth

/-! # The radial leading term in Corollary 10.2

Beyond the unit sphere the lower-degree polynomial contributes at
most a constant times the D-th power of the radius to the radial
inner product. -/

noncomputable section
namespace Stability.Moments.Polynomial

variable {ι : Type} [Fintype ι] {D : ℕ} {f : ι → Poly ι}

def Leading (D : ℕ) (f : ι → Poly ι) : Prop :=
  ∃ γ > (0 : ℝ), ∃ p : ι → Poly ι, (∀ i, (p i).totalDegree < D) ∧
    ∀ x, original f x = (-γ * ‖euclid x‖^(D-1)) • x + original p x

theorem read_mass_bound {p : Poly ι} (hp : p.totalDegree ≤ D)
    {x : ι → ℝ} (hx : 1 ≤ ‖euclid x‖) :
    |read x p| ≤ mass p * ‖euclid x‖^D := by
  change |MvPolynomial.eval₂ (algebraMap ℚ ℝ) x p| ≤ _
  rw [MvPolynomial.eval₂_eq, mass, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply Finset.sum_le_sum
  intro α hα
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ α.support, ‖euclid x‖ ^ α i := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans (le_length x)) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hx ((MvPolynomial.le_totalDegree hα).trans hp)

theorem original_mass_bound {p : ι → Poly ι} (hp : ∀ i, (p i).totalDegree ≤ D)
    {x : ι → ℝ} (hx : 1 ≤ ‖euclid x‖) :
    ‖euclid (original p x)‖ ≤ (factor ι * ∑ i, mass (p i)) * ‖euclid x‖^D := by
  refine (length_le _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg _)
  have hs : 0 ≤ ∑ i, mass (p i) := Finset.sum_nonneg fun _ _ => mass_nonneg _
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi : mass (p i) ≤ ∑ j, mass (p j) :=
    Finset.single_le_sum (f := fun j => mass (p j)) (fun _ _ => mass_nonneg _) (Finset.mem_univ i)
  exact (read_mass_bound (hp i) hx).trans (mul_le_mul_of_nonneg_right hi (by positivity))

theorem Leading.inward (hd : 2 ≤ D) (h : Leading D f) : Inward D f := by
  obtain ⟨γ, hγ, p, hp, he⟩ := h
  let K := factor ι * ∑ i, mass (p i)
  have hc : 0 < γ/2 := half_pos hγ
  refine ⟨γ/2, hc, max 1 (K / (γ/2)), fun x hx => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := max_le_iff.mp hx
  have hk : K ≤ ‖euclid x‖ * (γ/2) := (div_le_iff₀ hc).mp hx₂
  have hd' (i) : (p i).totalDegree ≤ D-1 := Nat.le_sub_one_of_lt (hp i)
  have hb : ‖euclid (original p x)‖ ≤ ‖euclid x‖ * (γ/2) * ‖euclid x‖^(D-1) :=
    (original_mass_bound hd' hx₁).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  rw [he, map_add, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  refine (add_le_add le_rfl ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))).trans_eq ?_
  rw [show D+1 = D-1+2 by omega, pow_add]
  ring

end Stability.Moments.Polynomial
