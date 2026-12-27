import Stability.AppendixC.SlitBasis
import Stability.AppendixC.SlitLaurent

/-! # The rational polynomial rows and the analytic Laurent functional -/
noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset

theorem laurent_row (j : ℕ) (B : ℕ →₀ ℚ) :
    laurent j (1/(1+j)) (fun m => (B m : ℂ)) = (row j B : ℂ) := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range B.support
  have hn : B.support ⊆ range (j+N) :=
    hN.trans (range_mono (by omega))
  rw [row,Finsupp.linearCombination_apply,
    B.sum_of_support_subset hn _ (by simp),sum_range_add]
  have hz : ∑ m ∈ range j, B m • coeff j m = 0 :=
    sum_eq_zero fun m hm => by simp [coeff,not_le.mpr (mem_range.mp hm)]
  rw [hz,zero_add,laurent,tsum_eq_sum (s := range N),Rat.cast_sum]
  · refine sum_congr rfl ?_
    intro m _
    rw [← rate_strength]
    simp [weight,coeff,mul_comm]
  intro k hk
  have h : B (j+k) = 0 := by
    by_contra hne
    have := mem_range.mp (hN (Finsupp.mem_support_iff.mpr hne))
    exact hk (mem_range.mpr (by omega))
  simp [h]

theorem isolate {I : Set ℕ} (h₀ : 0 ∉ I) (hg : ∀ N, ∃ j ≥ N, j ∉ I)
    {n : ℕ} (hn : n ∈ I) (t : ℕ) :
    ∃ B : ℕ →₀ ℚ, (∀ m < t, B m = 0) ∧
      ∀ j ∈ I, laurent j (1/(1+j)) (fun m => (B m : ℂ)) = if j = n then 1 else 0 := by
  obtain ⟨B,hB,he⟩ := polynomial h₀ hg hn t
  exact ⟨B,hB,fun j hj => by rw [laurent_row,he j hj]; split <;> simp⟩

end Stability.Slit.Interpolation

