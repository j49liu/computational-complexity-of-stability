import Stability.Section02.Polynomial

/-! ## Componentwise Taylor tails in Section 2

The decoder bounds finite sums of vector norms. Calling its cutoff at
an integer radius at least R and at one extra bit of precision gives
the strict bound on the infinite tail in each coordinate. -/
noncomputable section
namespace Stability.Taylor
open Plane Pad Power Filter Topology
variable {n : ℕ}

theorem component_le (x : Space n) (i : Axis n) : |component i x| ≤ ‖x‖ := by
  cases i with
  | inl j => exact (norm_le_pi_norm x.1 j).trans (norm_fst_le x)
  | inr j => exact (norm_le_pi_norm x.2 j).trans (norm_snd_le x)

def tailTerm (A : Multi n → Space n) (i : Axis n) (R : ℝ) (N : ℕ) (k : Multi n) :=
  if N < degree k then |component i (A k)| * R ^ degree k else 0

theorem strict_tail {A : Multi n → Space n} {M j N : ℕ}
    (ht : AbsoluteTail A M (j+1) N) {R : ℝ} (hr : 0 < R) (hm : R ≤ M) (i : Axis n) :
    Summable (tailTerm A i R N) ∧
    (∑' k, tailTerm A i R N k) < 1 / (2:ℝ)^j := by
  have h (s : Finset (Multi n)) :
      ∑ k ∈ s, tailTerm A i R N k ≤ (1:ℝ)/2^(j+1) := by
    simp only [tailTerm,← Finset.sum_filter]
    refine le_trans ?_ (ht (s.filter fun k => N < degree k)
      (fun k hk => (Finset.mem_filter.mp hk).2.le))
    refine Finset.sum_le_sum ?_
    intro k _
    rw [mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ hr.le hm _) (component_le _ _) (abs_nonneg _)
      (by positivity)
  have hs : Summable (tailTerm A i R N) :=
    summable_of_sum_le (fun k => by unfold tailTerm; split <;> positivity) h
  exact ⟨hs,(le_of_tendsto hs.hasSum (Eventually.of_forall h)).trans_lt
    (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega)))⟩

theorem component_cutoff {p : Program n} {e : ℕ} {F : Space n → Space n}
    {A : Multi n → Space n} (h : ExactName p e A F) {R : ℝ} (hr : 0 < R) (j : ℕ) :
    ∃ N, p.cutoff e ⌈R⌉₊ (j+1) N ∧
      ∀ N', p.cutoff e ⌈R⌉₊ (j+1) N' → ∀ i, Summable (tailTerm A i R N') ∧
      (∑' k, tailTerm A i R N' k) < 1 / (2:ℝ)^j := by
  obtain ⟨N,hN⟩ := h.stop ⌈R⌉₊ (j+1) (by omega)
  exact ⟨N,hN,fun _ h' => strict_tail (h.tail _ _ (by omega) _ h') hr (Nat.le_ceil R)⟩

end Stability.Taylor
