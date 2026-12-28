import Stability.AppendixD.Passage

/-! # Logarithmic gain over a finite or infinite sequence of turns

Charge each positive increment against the decrease of the truncated
cosine. This retains the linear loss in the homogeneous case.
-/
noncomputable section
namespace Stability.Isolation.Passage
open Real Set Filter Topology

variable {l a b u v β loss : ℝ}

/-- The factor β measures how much radial gain one unit of phase
decrease can pay for. -/
theorem Step.budget (h : Step l a b) (hp : 0 ≤ β)
    (near : Near a → v - u ≤ -loss)
    (far : ¬Near a → v - u ≤ β * (l/256) - loss) :
    v + β * level b ≤ u + β * level a - loss := by
  by_cases hx : Near a
  · linarith [near hx,mul_le_mul_of_nonneg_left h.mono hp]
  linarith [far hx,mul_le_mul_of_nonneg_left (h.drop hx) hp]

theorem cumulative {y p : ℕ → ℝ} {m : ℕ} (hp : 0 ≤ β)
    (h : ∀ i < m, y (i+1) + β * level (p (i+1)) ≤ y i + β * level (p i) - loss) :
    y m - y 0 ≤ 2*β - m*loss := by
  have step (k : ℕ) (hk : k ≤ m) :
      y k + β * level (p k) ≤ y 0 + β * level (p 0) - k*loss := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),h k hk]
  linarith [step m le_rfl,mul_le_mul_of_nonneg_left (bounds (p m)).1 hp,
    mul_le_mul_of_nonneg_left (bounds (p 0)).2 hp]

theorem decay {y p : ℕ → ℝ} (hp : 0 ≤ β) (hl : 0 < loss)
    (h : ∀ i, y (i+1) + β * level (p (i+1)) ≤ y i + β * level (p i) - loss) :
    Tendsto y atTop atBot := by
  refine tendsto_atBot.mpr fun b => ?_
  obtain ⟨m,hm⟩ := exists_nat_gt ((y 0 + 2*β - b) / loss)
  filter_upwards [eventually_ge_atTop m] with k hk
  have hh := (div_lt_iff₀ hl).mp (hm.trans_le (Nat.cast_le.mpr hk))
  linarith [cumulative (y := y) (p := p) (m := k) hp (loss := loss) (fun i _ => h i)]

/-- The first and last pieces can each cost δ. The estimate is valid
on any bounded interval of clock time, regardless of the initial phase. -/
theorem segment {y p θ : ℝ → ℝ} {δ : ℝ} (ha : a ≤ b)
    (hc : ContinuousOn θ (Icc a b)) (hm : MonotoneOn θ (Icc a b))
    (hp : 0 ≤ β) (hd : 0 ≤ δ)
    (hs : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → θ v ≤ θ u + 1 → y v - y u ≤ δ)
    (hf : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ∀ j : ℤ, θ u = j → θ v = θ u + 1 →
      y v + β * level (p v) ≤ y u + β * level (p u)) :
    y b - y a ≤ 2*δ + 2*β := by
  let j := ⌈θ a⌉
  have hj : θ a ≤ (j:ℝ) := Int.le_ceil _
  have hj' : (j:ℝ) < θ a + 1 := Int.ceil_lt_add_one _
  have ha' := left_mem_Icc.mpr ha
  have hb' := right_mem_Icc.mpr ha
  by_cases h : θ b ≤ j
  · linarith [hs _ ha' _ hb' ha (h.trans hj'.le)]
  have loop (k : ℕ) (hk : (j:ℝ)+k ≤ θ b) :
      ∃ t ∈ Icc a b, θ t = (j:ℝ)+k ∧ y t + β*level (p t) ≤ y a + δ + β := by
    induction k with
    | zero =>
      obtain ⟨t,ht,he⟩ := intermediate_value_Icc ha hc
        (show (j:ℝ) ∈ Icc (θ a) (θ b) from ⟨hj,by simpa using hk⟩)
      refine ⟨t,ht,by simpa using he,?_⟩
      linarith [hs _ ha' _ ht ht.1 (he.trans_le hj'.le),
        mul_le_mul_of_nonneg_left (bounds (p t)).2 hp]
    | succ k ih =>
      obtain ⟨v,hv,he⟩ := intermediate_value_Icc ha hc
        (show (j:ℝ)+↑(k+1) ∈ Icc (θ a) (θ b) from ⟨by push_cast; linarith,hk⟩)
      rw [Nat.cast_succ] at he hk
      obtain ⟨u,hu,hu',hb⟩ := ih (by linarith)
      have huv : u ≤ v := by
        by_contra! hh
        linarith [hm hv hu hh.le]
      refine ⟨v,hv,by push_cast; exact he,?_⟩
      exact (hf _ hu _ hv huv (j+k) (by push_cast; exact hu') (by linarith)).trans hb
  let m := ⌊θ b - j⌋₊
  have hm' : (m:ℝ) ≤ θ b - j := Nat.floor_le (by linarith)
  obtain ⟨t,ht,he,hu⟩ := loop m (by linarith)
  have he' : θ b - j < (m:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [hs _ ht _ hb' ht.2 (by linarith),mul_le_mul_of_nonneg_left (bounds (p t)).1 hp]

end Stability.Isolation.Passage
