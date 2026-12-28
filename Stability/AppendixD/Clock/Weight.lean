import Stability.AppendixD.Clock.Chart

/-! # A positive, bounded weight on the whole clock circle

The numerator is the sum of squares obtained by clearing the poles
in the positive derivative. At a pole exactly one summand survives. -/

noncomputable section
namespace Stability.Isolation.Clock.Grid
open Real Set Finset Offsets
variable {m : ℕ} {N t : ℝ}

def numerator (m : ℕ) (t : ℝ) :=
  ∑ i : Fin m, (-residue α β i / 2) * bundle α (univ.erase i) t ^ 2

def denominator (m : ℕ) (N t : ℝ) :=
  bundle (α (m := m)) univ t ^ 2 +
    N^2 * (bundle (β (m := m)) univ t - bundle (α (m := m)) univ t)^2

def weight (m : ℕ) (N t : ℝ) := numerator m t / denominator m N t

theorem distinct {a b : ℝ} (hab : a ≠ b) (ht : factor a t = 0) : factor b t ≠ 0 := by
  intro hz
  unfold factor at ht hz
  have h : (a-b)*cos (t/2) = 0 := by linarith
  have hc := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)
  rw [hc,mul_zero,sub_zero] at ht
  have he := sin_sq_add_cos_sq (t/2)
  simp [hc,ht] at he

theorem denom_pos (m : ℕ) (hN : 0 < N) (t : ℝ) : 0 < denominator m N t := by
  unfold denominator
  by_cases h : ∀ i : Fin m, factor (α i) t ≠ 0
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (bundle_ne h)) (by positivity)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hu := bundle_ne (a := β) fun j => distinct (disjoint i j) hi
  rw [bundle_zero hi,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,sub_zero]
  exact mul_pos (sq_pos_of_pos hN) (sq_pos_of_ne_zero hu)

theorem numer_pos (m : ℕ) [NeZero m] (t : ℝ) : 0 < numerator m t := by
  have he : ∃ i : Fin m, ∀ j ∈ univ.erase i, factor (α j) t ≠ 0 := by
    by_cases h : ∀ i : Fin m, factor (α i) t ≠ 0
    · exact ⟨0,fun j _ => h j⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact ⟨i,fun j hj => distinct (α_mono.injective.ne (mem_erase.mp hj).1.symm) hi⟩
  obtain ⟨i,hi⟩ := he
  have hp (j : Fin m) : 0 < -residue α β j / 2 := div_pos (neg_pos.mpr (pole_sign j)) (by norm_num)
  apply Finset.sum_pos' (fun j _ => mul_nonneg (hp j).le (sq_nonneg _))
  exact ⟨i,mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero (prod_ne_zero_iff.mpr hi))⟩

theorem weight_pos (m : ℕ) [NeZero m] (hN : 0 < N) (t : ℝ) : 0 < weight m N t :=
  div_pos (numer_pos m t) (denom_pos m hN t)

theorem weight_continuous (m : ℕ) (hN : 0 < N) : Continuous (weight m N) := by
  apply Continuous.div _ _ (fun t => (denom_pos m hN t).ne')
  · unfold numerator bundle product
    fun_prop
  unfold denominator bundle product
  fun_prop

theorem weight_bounded (m : ℕ) (hN : 0 < N) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc 0 (2*π), |weight m N t| ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((weight_continuous m hN).continuousOn (s := Icc 0 (2*π)))
  exact ⟨max B 1,by positivity,fun t ht =>
    (Real.norm_eq_abs (weight m N t)) ▸ (hB t ht).trans (le_max_left _ _)⟩

private theorem bundle_sq_shift (a : Fin m → ℝ) (s : Finset (Fin m)) (t : ℝ) :
    bundle a s (t+2*π)^2 = bundle a s t ^ 2 := by
  rw [bundle_shift,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  simp

theorem weight_periodic (m : ℕ) (N : ℝ) : Function.Periodic (weight m N) (2*π) := by
  intro t
  unfold weight numerator denominator
  simp only [bundle_sq_shift]
  rw [bundle_shift,bundle_shift,← mul_sub,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
  simp

theorem numerator_eq (h : ∀ i : Fin m, factor (α i) t ≠ 0) :
    numerator m t = slope (α (m := m)) β t * bundle (α (m := m)) univ t ^ 2 := by
  rw [slope,sum_mul]
  apply sum_congr rfl
  intro i _
  have he : bundle (α (m := m)) univ t = factor (α i) t * bundle α (univ.erase i) t :=
    (product_erase α _ (mem_univ i) _ _).symm
  rw [he,mul_pow]
  have := h i
  field_simp

theorem weight_deriv (N : ℝ) (h : ∀ i : Fin m, factor (α i) t ≠ 0) :
    weight m N t = deriv (chart (α (m := m)) β) t * kernel N (chart (α (m := m)) β t) := by
  rw [weight,numerator_eq h,(chart_deriv (b := β) α_mono.injective h).deriv,kernel,denominator,chart]
  have hn := bundle_ne h
  generalize bundle (α (m := m)) univ t = V at hn ⊢
  generalize bundle (β (m := m)) univ t = U
  have he : 1 + N^2*(U/V-1)^2 = (V^2 + N^2*(U-V)^2)/V^2 := by
    field_simp
  rw [he,one_div,inv_div,← mul_div_assoc]

end Stability.Isolation.Clock.Grid
