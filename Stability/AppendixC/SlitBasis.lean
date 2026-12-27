import Stability.AppendixC.SlitIndependence

/-! # Rational polynomials isolating a single Laurent coefficient

Separate the target vector from the algebraic span of all columns beyond
a cutoff. A separating functional would give a nonzero formal dependence
whose support omits arbitrarily large indices. This is impossible by
`row_independence`. Consequently a finite rational combination suffices. -/

noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset Classical

def column (I : Set ℕ) (m : ℕ) : ℕ →₀ ℚ :=
  ∑ j ∈ range (m+1), if j ∈ I then
    (rate j ^ (m-j) / (m-j).factorial) • Finsupp.single j (1:ℚ) else 0

theorem span_columns {I : Set ℕ} (h₀ : 0 ∉ I) (hg : ∀ N, ∃ j ≥ N, j ∉ I)
    {n : ℕ} (hn : n ∈ I) (t : ℕ) :
    Finsupp.single n (1:ℚ) ∈ Submodule.span ℚ (Set.range (fun m => column I (t+m))) := by
  by_contra h
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem h
  let v (j : ℕ) : ℝ := if j ∈ I then (f (Finsupp.single j 1) : ℝ) else 0
  have hv : v 0 = 0 := by simp [v,h₀]
  have hnz : ∃ j, v j ≠ 0 := ⟨n,by simp [v,hn,hf]⟩
  have he : ∀ᶠ m in atTop, ∑ j ∈ range (m+1),
      v j * ((rate j : ℝ)^(m-j) / (m-j).factorial) = 0 := by
    filter_upwards [eventually_ge_atTop t] with m hm
    have hfm : f (column I m) = 0 := by
      apply hk
      apply Submodule.subset_span
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      exact ⟨k,rfl⟩
    rw [column,map_sum] at hfm
    have heq := congrArg (fun q : ℚ => (q:ℝ)) hfm
    simp only [Rat.cast_sum,Rat.cast_zero] at heq
    rw [← heq]
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : j ∈ I
    · simp only [v,hj,ite_true,map_smul,smul_eq_mul]
      push_cast
      ring
    · simp [v,hj]
  obtain ⟨N,hN⟩ := eventually_atTop.1 (row_independence hv hnz he)
  obtain ⟨j,hj,hj'⟩ := hg N
  exact hN _ hj (by simp [v,hj'])

def coeff (j m : ℕ) : ℚ := if j ≤ m then rate j ^ (m-j) / (m-j).factorial else 0

def row (j : ℕ) := Finsupp.linearCombination ℚ (coeff j)

theorem column_apply {I : Set ℕ} {j : ℕ} (hj : j ∈ I) (m : ℕ) :
    column I m j = coeff j m := by
  rw [column,Finsupp.finsetSum_apply]
  by_cases hm : j ≤ m
  · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
    · simp [hj,coeff,hm]
    intro b _ hb
    by_cases h : b ∈ I <;> simp [h,hb]
  · rw [coeff,ite_eq_right hm]
    apply sum_eq_zero
    intro b hb
    have hbj : b ≠ j := by have := mem_range.mp hb; omega
    by_cases h : b ∈ I <;> simp [h,hbj]

theorem polynomial {I : Set ℕ} (h₀ : 0 ∉ I) (hg : ∀ N, ∃ j ≥ N, j ∉ I)
    {n : ℕ} (hn : n ∈ I) (t : ℕ) :
    ∃ B : ℕ →₀ ℚ, (∀ m < t, B m = 0) ∧
      ∀ j ∈ I, row j B = if j = n then 1 else 0 := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (span_columns h₀ hg hn t)
  let B : ℕ →₀ ℚ := ∑ m ∈ c.support, Finsupp.single (t+m) (c m)
  refine ⟨B,?_,?_⟩
  · intro m hm
    unfold B
    rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun j _ => by simp [show t+j ≠ m by omega]
  intro j hj
  have hjc := congrArg (fun w : ℕ →₀ ℚ => w j) hc
  simp only [Finsupp.sum,Finsupp.finsetSum_apply,Finsupp.smul_apply,column_apply hj,
    Finsupp.single_apply,smul_eq_mul] at hjc
  simpa only [B,row,map_sum,Finsupp.linearCombination_single,smul_eq_mul,eq_comm (a := n)]
    using hjc

end Stability.Slit.Interpolation

