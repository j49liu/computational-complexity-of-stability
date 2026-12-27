import Mathlib

/-! # Vanishing of the interior binomial weights

Normalize a putative formal dependence at its first nonzero index.
Every fixed later index has an exponentially decaying weight. For the
remaining indices we use the bound `choose m j ≤ (j+1)^(m-j)`, then sum
a geometric series uniformly over the row. -/

noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset

theorem choose_le {m j : ℕ} (h : j ≤ m) : m.choose j ≤ (j+1)^(m-j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  have hfac : (j+k).factorial ≤ (j+1)^k * j.factorial * k.factorial := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc,Nat.factorial_succ,Nat.factorial_succ k,pow_succ]
      calc
        _ ≤ ((j+1)*(k+1)) * ((j+1)^k * j.factorial * k.factorial) :=
          Nat.mul_le_mul (by nlinarith) (ih (Nat.le_add_right ..))
        _ = _ := by ring
  apply le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  apply le_of_mul_le_mul_right _ (Nat.factorial_pos j)
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j k)
  rw [Nat.add_sub_cancel_left] at he
  rw [mul_right_comm _ k.factorial, he, mul_right_comm _ k.factorial]
  exact hfac

def entry (d : ℕ → ℝ) (m j : ℕ) := (m.choose j:ℝ) * d j ^ (m-j)

def inner (d : ℕ → ℝ) (m j : ℕ) := if j = 0 then (0:ℝ) else entry d m j

variable {d : ℕ → ℝ}

theorem inner_nonneg (hp : ∀ j, 0 < d j) (m j : ℕ) : 0 ≤ inner d m j := by
  unfold inner entry
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (hp j).le _)

theorem inner_limit (hp : ∀ j, 0 < d j) (hl : ∀ j, 0 < j → d j < 1) (j : ℕ) :
    Tendsto (fun m => inner d m j) atTop (𝓝 0) := by
  by_cases hj : j = 0
  · simp [inner,hj]
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one j (hp j).le
    (hl j (by omega))).div_const (d j ^ j)
  rw [zero_div] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun m => inner_nonneg hp m j) ?_
  filter_upwards [eventually_ge_atTop j] with m hm
  simp only [inner,hj,ite_false,entry]
  rw [le_div_iff₀ (pow_pos (hp j) _),mul_assoc,← pow_add,Nat.sub_add_cancel hm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow m j)
    (pow_nonneg (hp j).le m)

theorem geometric {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1/2) (k : ℕ) :
    ∑ j ∈ range k, δ^(k-j) ≤ 2*δ := by
  have hb : (∑ j ∈ range k, δ^j) ≤ 2 := by
    have hn : 0 ≤ ∑ j ∈ range k, δ^j := sum_nonneg fun _ _ => by positivity
    nlinarith [geom_sum_mul δ k, pow_nonneg hδ.le k]
  calc
    _ = (∑ j ∈ range k, δ^(k-1-j))*δ := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro j hj
      rw [← pow_succ, show k-1-j+1 = k-j by have := mem_range.mp hj; omega]
    _ ≤ _ := by rw [sum_range_reflect (fun i => δ^i)]; gcongr

def mass (d : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range m, inner d m j

theorem mass_limit (hp : ∀ j, 0 < d j) (hl : ∀ j, 0 < j → d j < 1)
    (hd : Tendsto (fun j : ℕ => ((j:ℝ)+1)*d j) atTop (𝓝 0)) :
    Tendsto (mass d) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := min (ε/4) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually_lt_const hδ)
  have hh := tendsto_finsetSum (range N) fun j _ => inner_limit hp hl j
  simp only [sum_const_zero] at hh
  filter_upwards [eventually_ge_atTop N,hh.eventually_lt_const (show (0:ℝ)<ε/2 by positivity)]
    with m hm hsmall
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hn : 0 ≤ mass d (N+k) := sum_nonneg fun j _ => inner_nonneg hp _ _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn,mass,sum_range_add]
  have hb : (∑ j ∈ range k, inner d (N+k) (N+j)) ≤ 2*δ := by
    refine le_trans (sum_le_sum ?_) (geometric hδ (min_le_right ..) k)
    intro j hj
    unfold inner
    split
    · positivity
    unfold entry
    have hjk := (mem_range.mp hj).le
    have hpow := choose_le (show N+j ≤ N+k by omega)
    calc
      _ ≤ (((N+j:ℕ):ℝ)+1)^((N+k)-(N+j)) * d (N+j)^((N+k)-(N+j)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpow) (pow_nonneg (hp _).le _)
      _ ≤ _ := by
        rw [← mul_pow,Nat.add_sub_add_left]
        exact pow_le_pow_left₀ (mul_nonneg (by positivity) (hp _).le)
          (hN _ (Nat.le_add_right N j)).le _
  linarith [show δ ≤ ε/4 from min_le_left ..]

end Stability.Slit.Interpolation

