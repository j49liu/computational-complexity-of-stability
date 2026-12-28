import Stability.AppendixD.Clock.Weight

/-! # The chart on each open arc of the rational grid -/

noncomputable section
namespace Stability.Isolation.Clock.Grid
open Real Set Offsets
variable {m : ℕ} {t : ℝ}

def Regular (m : ℕ) (t : ℝ) := ∀ j : Endpoint m, factor (node j) t ≠ 0

theorem phase_formula (h : Regular m t) :
    basePhase m t = ripple (chart (α (m := m)) β t) := by
  have hα (i : Fin m) : factor (α i) t ≠ 0 := h (i,false)
  have hβ (i : Fin m) : factor (β i) t ≠ 0 := h (i,true)
  have hr : 1 / chart (α (m := m)) β t = chart (β (m := m)) α t := by
    rw [chart,chart,one_div,inv_div]
  rw [ripple,hr,chart_formula α_mono.injective hα,chart_formula β_mono.injective hβ]
  have hsum : ∑ j : Endpoint m, (coeffAt j * cotHalf (t-cut j) - coeffAt j * node j) =
      (∑ i : Fin m, residue α β i * piece (α i) t) +
      ∑ i : Fin m, residue β α i * piece (β i) t := by
    rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool,coeffAt,cut,node,ite_true,Bool.false_eq_true,ite_false,
      piece_formula (hα i),piece_formula (hβ i)]
    ring
  rw [Finset.sum_sub_distrib] at hsum
  unfold basePhase phaseConst
  linarith

variable [NeZero m]

theorem slope_pos (h : Regular m t) : 0 < slope (α (m := m)) β t := by
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  exact div_pos (neg_pos.mpr (pole_sign i))
    (mul_pos zero_lt_two (sq_pos_of_ne_zero (h (i,false))))

theorem branch {a b : ℝ} (N : ℝ) (hab : a < b) (h : ∀ t ∈ Ioo a b, Regular m t) :
    Branch N (weight m N) (basePhase m) (chart (α (m := m)) β) a b := by
  have hα (t) (ht : t ∈ Ioo a b) (i : Fin m) : factor (α i) t ≠ 0 := h t ht (i,false)
  have hd (t) (ht : t ∈ Ioo a b) := chart_deriv (b := β) α_mono.injective (hα t ht)
  exact ⟨hab,fun t ht => (hd t ht).differentiableAt,
    fun t ht => (hd t ht).deriv.symm ▸ slope_pos (h t ht),
    fun t ht => weight_deriv N (hα t ht),fun t ht => phase_formula (h t ht)⟩

theorem regular_bound (i : Fin m) (h0 : 0 < t) (h₁ : t < poleEnd cut i)
    (hne : ∀ j : Endpoint m, t ≠ cut j) : Regular m t := by
  intro j
  apply factor_ne _ _ (hne j)
  · linarith [(show angle (node j) < 2*π from (interior j).2)]
  rw [poleEnd] at h₁
  split at h₁
  · rename_i hi
    subst i
    have h : cut ((0:Fin m),false) ≤ angle (node j) := by
      rcases j with ⟨j,_|_⟩
      · exact order.poles.monotone (Fin.zero_le _)
      exact (order.poles.monotone (Fin.zero_le _)).trans (order.pair _).le
    linarith
  linarith [(interior (i,false)).2,(show 0 < angle (node j) from (interior j).1)]

omit [NeZero m] in
theorem regular_neg (i : Fin m) (h : t ∈ Ioo (cut (i,false)) (cut (i,true))) : Regular m t := by
  have ht := (interior (i,false)).1.trans h.1
  have hu : t < 2*π := h.2.trans (interior (i,true)).2
  intro j
  apply factor_ne
  · linarith [(show angle (node j) < 2*π from (interior j).2)]
  · linarith [(show 0 < angle (node j) from (interior j).1)]
  change t ≠ cut j
  rcases j with ⟨j,_|_⟩
  · rcases le_or_gt j i with hj|hj
    · exact ((order.poles.monotone hj).trans_lt h.1).ne'
    exact (h.2.trans (order.next i j hj)).ne
  rcases lt_or_ge j i with hj|hj
  · exact ((order.next j i hj).trans h.1).ne'
  exact (h.2.trans_le (order.zeros.monotone hj)).ne

theorem pos_lt (i : Fin m) : cut (i-1,true) < poleEnd cut i := by
  rw [poleEnd]
  split
  · linarith [(interior (i-1,true)).2,(interior (i,false)).1]
  exact order.next _ _ (prev_lt ‹i ≠ 0›)

theorem regular_pos (i : Fin m) (h : t ∈ Ioo (cut (i-1,true)) (poleEnd cut i)) :
    Regular m t := by
  apply regular_bound i ((interior _).1.trans h.1) h.2
  rintro ⟨j,b⟩
  by_cases hj : j ≤ i-1
  · have he : cut (j,true) < t := (order.zeros.monotone hj).trans_lt h.1
    cases b
    · exact ((order.pair _).trans he).ne'
    exact he.ne'
  have hi : i ≠ 0 := by rintro rfl; exact hj (last_index j)
  have he : t < cut (j,false) := by
    have hu := h.2
    rw [poleEnd,ite_eq_right hi] at hu
    exact hu.trans_le (order.poles.monotone (le_of_not_gt (mt le_prev hj)))
  cases b
  · exact he.ne
  exact (he.trans (order.pair _)).ne

end Stability.Isolation.Clock.Grid
