import Stability.Section02.LocalNormalize

/-! # A single coefficient certificate bounds the whole clipped field

These are the unit-cube versions of Plane.CubeTaylorBounds and
Plane.CubeTaylorOracle. Each proof uses only a series on the unit cube
and absolute tail information on the double cube. -/
noncomputable section
namespace Stability.LocalTaylor.UnitName
open Plane Pad Power Euler Finset Filter
variable {n e d N i : ℕ} {A : Multi n → Space n} {F : Space n → Space n}
    {p : Program n} {x : Space n} {V : Args → ℕ}

theorem series (h : UnitName p e A F) (hx : ‖x‖ ≤ 1) :
    Tendsto (fun m => ∑ k ∈ range m, term A x k) atTop (nhds (F x)) :=
  ((enumerate n).hasSum_iff.mpr (h.represents x hx)).tendsto_sum_nat

theorem estimate (h : UnitName p e A F) (ht : AbsoluteTail A 2 d N)
    (hd : 0 < d) (hx : ‖x‖ ≤ 1) :
    ‖(∑ k ∈ range (cut n N), term A x k) - F x‖ ≤ (1:ℝ)/d := by
  rw [norm_sub_rev]
  apply le_of_tendsto (((h.series hx).sub_const _).norm)
  filter_upwards [eventually_ge_atTop (cut n N)] with m hm
  rw [← sum_Ico_eq_sub _ hm]
  refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans ((Power.interval ht m).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le))))
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_mono _ (hx.trans (by norm_num))) (norm_nonneg _)

theorem bounds {M : ℕ} (h : UnitName p e A F) (ht : AbsoluteTail A 2 1 N)
    (hc : ∀ k < cut n N, weight A 2 k ≤ (M:ℝ)) :
    Bounds F 0 (cut n N * M + 1) := by
  have hb : ∀ᶠ m in atTop, ∑ k ∈ range m, weight A 2 k ≤ ↑(cut n N * M + 1 : ℕ) := by
    filter_upwards [eventually_ge_atTop (cut n N)] with m hm
    rw [← sum_range_add_sum_Ico _ hm,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    refine add_le_add ?_ ((Power.interval ht m).trans (by norm_num))
    simpa using sum_le_sum (s := range (cut n N))
      (fun k hk => hc k (mem_range.mp hk))
  constructor
  · intro x hx
    simp only [Nat.cast_zero,zero_add] at hx
    apply le_of_tendsto (h.series hx).norm
    filter_upwards [hb] with m hm
    refine (norm_sum_le ..).trans ((sum_le_sum fun k _ => ?_).trans hm)
    rw [term,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_mono _ (hx.trans (by norm_num))) (norm_nonneg _)
  intro x y hx hy
  simp only [Nat.cast_zero,zero_add] at hx hy
  apply le_of_tendsto ((h.series hx).sub (h.series hy)).norm
  filter_upwards [hb] with m hm
  rw [← sum_sub_distrib]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [term,term,← sub_smul,norm_smul,Real.norm_eq_abs,weight,Nat.cast_ofNat]
  rw [mul_right_comm _ ‖A _‖]
  exact mul_le_mul_of_nonneg_right (by simpa using mono_diff _ le_rfl hx hy) (norm_nonneg _)

theorem cert (h : UnitName p e A F) (hd : 0 < d) :
    ∃ N l, Cert p e 2 d N l := by
  obtain ⟨N,hN⟩ := h.stop d hd
  have hv (k : ℕ) : ∃ v, p.coeff e (enumerate n k) (stored n v) := by
    obtain ⟨v,hv⟩ := h.get (enumerate n k)
    obtain ⟨u,hu⟩ := store v
    exact ⟨u,hu.symm ▸ hv⟩
  choose f hf using hv
  refine ⟨N,(List.range (cut n N)).map f,hN,fun k hk => ?_⟩
  simpa only [use,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk,
    Option.map_some,Option.getD_some] using hf k

theorem cap (h : UnitName p e A F) :
    (∃ M, Power.cap p e 0 M) ∧ ∀ M, Power.cap p e 0 M → Bounds F 0 M := by
  constructor
  · obtain ⟨N,l,hc⟩ := h.cert one_pos
    obtain ⟨b,hb⟩ := ((Set.finite_Iio (cut n N)).image (weight A 2)).bddAbove
    obtain ⟨m,hm⟩ := exists_nat_gt b
    refine ⟨_,(m,N,l),hc,fun k hk => ?_,rfl⟩
    unfold small
    rw [h.exactCoeff _ _ (hc.2 k hk),lt_div_iff₀' (by positivity)]
    exact (hb ⟨k,hk,rfl⟩).trans_lt hm
  rintro _ ⟨⟨m,N,l⟩,hc,hs,rfl⟩
  apply h.bounds (h.tail _ one_pos _ _ hc.1).2
  intro k hk
  have he := hs k hk
  unfold small at he
  rw [h.exactCoeff _ _ (hc.2 k hk),lt_div_iff₀' (by positivity)] at he
  exact he.le

theorem sample (h : UnitName p e A F)
    (he : ∀ q, point n (V q) = total n q) (hd : 0 < d) (hi : ‖point n i‖ ≤ 1) :
    (∃ j, Power.sample p V e d i j) ∧
      ∀ j, Power.sample p V e d i j → ‖point n j - F (point n i)‖ ≤ (1:ℝ)/d := by
  constructor
  · obtain ⟨N,l,hc⟩ := h.cert hd
    exact ⟨_,(2,N,l),hi.trans_lt (by norm_num),hc,rfl⟩
  rintro _ ⟨⟨R,N,l⟩,_,hc,rfl⟩
  have hs : total n (i,cut n N,l) =
      ∑ k ∈ Finset.range (cut n N), term A (point n i) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [term,h.exactCoeff _ _ (hc.2 k (Finset.mem_range.mp hk))]
  rw [he,hs]
  exact h.estimate (h.tail _ hd _ _ hc.1).2 hd hi

end Stability.LocalTaylor.UnitName
