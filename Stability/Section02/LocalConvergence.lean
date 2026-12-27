import Stability.Section02.LocalTails

/-! # Absolute convergence from cutoff answers

These estimates justify representing the ODE by a function on the whole
ambient space when the input only promises a series on an open cube.
Beyond the cube the value of the chosen function is immaterial. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Finset
variable {n e j N : ℕ} {r : ℝ} {A : Multi n → Space n}

theorem rat_surjective {q : ℚ} (h : 0 < q) : ∃ u, rat u = (q:ℝ) := by
  have hn := Rat.num_pos.mpr h
  have hd := q.pos
  have hp : 0 < q.num.natAbs := by omega
  refine ⟨Nat.pair (q.num.natAbs-1) (q.den-1),?_⟩
  rw [rat,Nat.unpair_pair]
  dsimp
  rw [← Nat.cast_add_one,← Nat.cast_add_one,Nat.sub_add_cancel hp,Nat.sub_add_cancel hd,
    Nat.cast_natAbs,abs_of_nonneg hn.le,Rat.cast_def]

theorem rat_between {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    ∃ u, a < rat u ∧ rat u < b := by
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  obtain ⟨u,hu⟩ := rat_surjective (q := q) (by exact_mod_cast ha.trans_lt hq)
  exact ⟨u,hu.symm ▸ hq,hu.symm ▸ hq'⟩

theorem Tail.summable (h : Tail A r j N) (hr : 0 ≤ r) :
    Summable (fun k => r^degree k * ‖A k‖) := by
  let s := (range (cut n N)).image (enumerate n)
  let w (k : Multi n) := r ^ degree k * ‖A k‖
  have hw (k : Multi n) : 0 ≤ w k := by unfold w; positivity
  refine summable_of_sum_le hw (c := (1:ℝ)/2^j + ∑ k ∈ s, w k) ?_
  intro t
  rw [← sum_filter_add_sum_filter_not t (fun k => N ≤ degree k)]
  refine add_le_add (h _ (fun k hk => (mem_filter.mp hk).2))
    (sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hw k))
  intro k hk
  have hdeg := (mem_filter.mp hk).2
  refine mem_image.mpr ⟨(enumerate n).symm k,mem_range.mpr ?_,Equiv.apply_symm_apply _ _⟩
  by_contra! he
  exact hdeg (by simpa using cut_le n N _ he)

theorem terms_summable (h : Summable (fun k => r^degree k * ‖A k‖))
    {x : Space n} (hx : ‖x‖ ≤ r) :
    Summable (fun k => monomial x k • A k) := by
  apply Summable.of_norm_bounded h
  intro k
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono _ hx) (norm_nonneg _)

theorem degree_pos {k : Multi n} (hk : k ≠ 0) : 0 < degree k := by
  by_contra! he
  have hz := Nat.eq_zero_of_le_zero he
  rw [degree,Nat.add_eq_zero_iff,Nat.add_eq_zero_iff] at hz
  have h : ∀ i, k.2 i = 0 := fun i =>
    Nat.eq_zero_of_le_zero ((single_le_sum (f := k.2) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      hz.2.le)
  exact hk (Prod.ext (Prod.ext hz.1.1 hz.1.2) (funext h))

def evaluate (A : Multi n → Space n) (x : Space n) := ∑' k, monomial x k • A k

@[simp] theorem evaluate_zero (A : Multi n → Space n) : evaluate A 0 = A 0 := by
  rw [evaluate,tsum_eq_single (0 : Multi n)]
  · simp [monomial]
  intro k hk
  have h := abs_mono k (show ‖(0 : Space n)‖ ≤ 0 by simp)
  rw [zero_pow (degree_pos hk).ne',abs_nonpos_iff] at h
  rw [h,zero_smul]

theorem local_sum (h : ∀ u, rat u < radius e → ∃ N, Tail A (rat u) 1 N)
    (x : Space n) (hx : ‖x‖ < radius e) :
    HasSum (fun k => monomial x k • A k) (evaluate A x) := by
  obtain ⟨u,hu,hr⟩ := rat_between (norm_nonneg x) hx
  obtain ⟨_,ht⟩ := h u hr
  exact (terms_summable (ht.summable (rat_pos _).le) hu.le).hasSum

theorem entire_sum (h : ∀ u, ∃ N, Tail A (rat u) 1 N) (x : Space n) :
    HasSum (fun k => monomial x k • A k) (evaluate A x) := by
  obtain ⟨u,hu,_⟩ := rat_between (norm_nonneg x) (lt_add_one ‖x‖)
  obtain ⟨_,ht⟩ := h u
  exact (terms_summable (ht.summable (rat_pos _).le) hu.le).hasSum

end Stability.LocalTaylor
