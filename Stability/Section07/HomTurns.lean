import Mathlib

/-! # Bounding a continuous lifted phase by its number of visits

Starting strictly above the initial value, use the intermediate
value theorem once per integer level. The phase can reverse between
the selected times. -/
namespace Stability.Homogeneous
open Set

variable {θ : ℝ → ℝ} {a b w : ℝ}

private theorem phase_visits (hab : a ≤ b) (hc : ContinuousOn θ (Icc a b))
    (hw : 0 < w) (n : ℕ) (hd : n * w < θ b - θ a) :
    ∃ t : Fin n → ℝ, StrictMono t ∧
      ∀ i, t i ∈ Ioo a b ∧ ∃ k : ℤ, θ (t i) = (k:ℝ)*w := by
  induction n generalizing a with
  | zero => exact ⟨Fin.elim0,Subsingleton.strictMono _,fun i => Fin.elim0 i⟩
  | succ n ih =>
    let k := ⌊θ a / w⌋ + 1
    have hk : θ a < (k:ℝ)*w := by
      rw [← div_lt_iff₀ hw]
      simp [k]
    have hu : (k:ℝ)*w ≤ θ a + w := by
      simp only [k,Int.cast_add,Int.cast_one,add_mul,one_mul]
      exact add_le_add_left ((le_div_iff₀ hw).mp (Int.floor_le (θ a / w))) _
    rw [Nat.cast_succ,add_mul,one_mul] at hd
    have hb : (k:ℝ)*w < θ b := by linarith [show 0 ≤ (n:ℝ)*w by positivity]
    obtain ⟨c,hc',he⟩ := intermediate_value_Ioo hab hc (show (k:ℝ)*w ∈ Ioo (θ a) (θ b) from
      ⟨hk,hb⟩)
    obtain ⟨t,ht,hm⟩ := ih hc'.2.le (hc.mono (Icc_subset_Icc hc'.1.le le_rfl)) (by linarith)
    refine ⟨Fin.cons c t,Fin.strictMono_cons.mpr ⟨fun i => (hm i).1.1,ht⟩,?_⟩
    rw [Fin.forall_fin_succ]
    refine ⟨⟨hc',k,he⟩,fun i => ?_⟩
    rw [Fin.cons_succ]
    exact ⟨⟨hc'.1.trans (hm i).1.1,(hm i).1.2⟩,(hm i).2⟩

theorem phase_bound {M : ℕ} (hab : a ≤ b) (hc : ContinuousOn θ (Icc a b)) (hw : 0 < w)
    (hh : ∀ (t : Fin (M+1) → ℝ), StrictMono t →
      (∀ i, t i ∈ Icc a b ∧ ∃ k : ℤ, θ (t i) = (k:ℝ)*w) → False) :
    |θ b - θ a| ≤ (M+1:ℝ)*w := by
  apply abs_le'.mpr
  constructor
  · by_contra! hd
    obtain ⟨t,ht,hm⟩ := phase_visits hab hc hw (M+1) (by rwa [Nat.cast_succ])
    exact hh t ht (fun i => ⟨Ioo_subset_Icc_self (hm i).1,(hm i).2⟩)
  · by_contra! hd
    obtain ⟨t,ht,hm⟩ := phase_visits hab hc.neg hw (M+1) (by
      rw [Nat.cast_succ]
      change _ < -θ b - -θ a
      linarith)
    apply hh t ht
    intro i
    obtain ⟨hi,k,he⟩ := hm i
    change -θ (t i) = _ at he
    exact ⟨Ioo_subset_Icc_self hi,-k,by rw [Int.cast_neg,neg_mul,← he,neg_neg]⟩

end Stability.Homogeneous
