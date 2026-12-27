import Stability.AppendixC.SlitKernelTail

/-! # The formal dependence obstruction for interpolation

After translating the first nonzero index to zero, multiply coefficient
`m` by `m! / c₀^m`. The resulting triangular recurrence has interior
mass tending to zero. Its solutions are bounded and eventually nonzero,
contradicting any unbounded set of omitted indices. -/

noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset

variable {d u : ℕ → ℝ}

def remSum (d u : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range m, u j * inner d m j

theorem rem_bound (hp : ∀ j, 0 < d j) {C : ℝ} {m : ℕ}
    (h : ∀ j < m, |u j| ≤ C) : |remSum d u m| ≤ C * mass d m := by
  rw [remSum,mass,mul_sum]
  refine le_trans (abs_sum_le_sum_abs ..) (sum_le_sum ?_)
  intro j hj
  rw [abs_mul,abs_of_nonneg (inner_nonneg hp m j)]
  exact mul_le_mul_of_nonneg_right (h _ (mem_range.mp hj)) (inner_nonneg hp m j)

theorem rem_eq (h₀ : d 0 = 1) {m : ℕ} (hm : 0 < m)
    (he : ∑ j ∈ range (m+1), u j * entry d m j = 0) :
    u 0 + remSum d u m + u m = 0 := by
  have h (j : ℕ) : u j * entry d m j = (if j = 0 then u 0 else 0) + u j * inner d m j := by
    by_cases hj : j = 0 <;> simp [inner,hj,entry,h₀]
  rw [sum_range_succ] at he
  conv at he => lhs; lhs; arg 2; ext j; rw [h j]
  rw [sum_add_distrib] at he
  simpa [entry,hm,remSum] using he

theorem obstruction (hp : ∀ j, 0 < d j) (hl : ∀ j, 0 < j → d j < 1)
    (h₀ : d 0 = 1) (hd : Tendsto (fun j : ℕ => ((j:ℝ)+1)*d j) atTop (𝓝 0))
    (hu : u 0 ≠ 0) (he : ∀ᶠ m in atTop, ∑ j ∈ range (m+1), u j * entry d m j = 0) :
    ∀ᶠ m in atTop, u m ≠ 0 := by
  have hr : ∀ᶠ m in atTop, u 0 + remSum d u m + u m = 0 := by
    filter_upwards [he,eventually_gt_atTop 0] with m hm hpos using rem_eq h₀ hpos hm
  have ht := mass_limit hp hl hd
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hr.and (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)))
  let C := (∑ j ∈ range N, |u j|) + 2 * |u 0|
  have hC : 2 * |u 0| ≤ C := le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _)
  have hCp : 0 ≤ C := le_trans (by positivity) hC
  have hb (m : ℕ) : |u m| ≤ C := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm : m < N
      · exact (single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _)
          (mem_range.mpr hm)).trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨heq,hle⟩ := hN m (by omega)
      rw [show u m = -(u 0 + remSum d u m) by linarith,abs_neg]
      refine (abs_add_le ..).trans ?_
      linarith [rem_bound hp ih,mul_le_mul_of_nonneg_left hle.le hCp]
  have ht' := ht.const_mul C
  rw [mul_zero] at ht'
  filter_upwards [hr,ht'.eventually_lt_const (abs_pos.mpr hu)] with m hm hsmall
  intro hmz
  have hm' : |remSum d u m| < |u 0| :=
    lt_of_le_of_lt (rem_bound hp (fun j _ => hb j)) hsmall
  rw [show remSum d u m = -u 0 by linarith,abs_neg] at hm'
  exact lt_irrefl _ hm'

end Stability.Slit.Interpolation

