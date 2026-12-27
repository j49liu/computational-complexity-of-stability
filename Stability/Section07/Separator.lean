import Stability.Section07.RationalBalls

/-! A rational separator with uniform margins on a compact set
and a disjoint closed set. No bounding box is needed for the closed
set. Products over the other neighborhoods clear all denominators. -/
noncomputable section
namespace Stability.Separation
open Set Filter Topology Metric
variable {ι : Type} [Fintype ι]

open Finset
variable {α : Type} [DecidableEq α]

def score (t : Finset α) (f : α → ℝ) :=
  8 * (∑ i ∈ t, ∏ j ∈ t.erase i, f j) - 2 * ∏ j ∈ t, f j

theorem high {t : Finset α} {f : α → ℝ} (hf : ∀ i, 1 ≤ f i)
    {i : α} (hi : i ∈ t) (h : f i ≤ 2) : 1 ≤ score t f := by
  have ho (s : Finset α) : 1 ≤ ∏ j ∈ s, f j := by
    simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (fun j _ => hf j)
  have ha := single_le_sum (f := fun i => ∏ j ∈ t.erase i, f j)
    (fun i _ => zero_le_one.trans (ho _)) hi
  rw [score,← mul_prod_erase t f hi]
  nlinarith [ho (t.erase i)]

theorem low {t : Finset α} {f : α → ℝ} (hf : ∀ i, 1 ≤ f i)
    (h : ∀ i ∈ t, 8 * t.card ≤ f i) : score t f ≤ -1 := by
  by_cases ht : t = ∅
  · simp [score,ht]
  have ho (s : Finset α) : 1 ≤ ∏ j ∈ s, f j := by
    simpa using Finset.prod_le_prod₀ (s := s) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) (fun j _ => hf j)
  have hle : (t.card:ℝ) * (8 * ∑ i ∈ t, ∏ j ∈ t.erase i, f j) ≤
      (t.card:ℝ) * ∏ j ∈ t, f j := by
    calc
      _ = ∑ i ∈ t, 8 * (t.card:ℝ) * ∏ j ∈ t.erase i, f j := by
        rw [← mul_assoc,mul_comm (t.card:ℝ),mul_sum]
      _ ≤ ∑ _i ∈ t, ∏ j ∈ t, f j := by
        refine sum_le_sum fun i hi => ?_
        exact (mul_le_mul_of_nonneg_right (h i hi)
          (zero_le_one.trans (ho (t.erase i)))).trans_eq (mul_prod_erase _ f hi)
      _ = _ := by simp
  have hc : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  unfold score
  linarith [le_of_mul_le_mul_left hle hc,ho t]

theorem separate {K F : Set (ι → ℝ)} (hk : IsCompact K) (hf : IsClosed F)
    (h : Disjoint K F) :
    ∃ p : Poly ι, (∀ x ∈ K, 1 ≤ eval x p) ∧ (∀ y ∈ F, eval y p ≤ -1) := by
  classical
  choose D hc hn hp hm using fun x : K =>
    around hf (show x.val ∉ F from fun hx => Set.disjoint_left.mp h x.property hx)
  obtain ⟨t,ht⟩ := hk.elim_finite_subcover (fun x : K => {y | eval y (D x) < 1})
    (fun x => isOpen_lt (hc x) continuous_const)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hp ⟨x,hx⟩⟩)
  obtain ⟨n,hN⟩ := pow_unbounded_of_one_lt (8 * (t.card:ℝ)) (by norm_num : (1:ℝ) < 2)
  let f (x : K) : Poly ι := 1 + (D x)^n
  let p : Poly ι := 8 * (∑ i ∈ t, ∏ j ∈ t.erase i, f j) - 2 * ∏ j ∈ t, f j
  have he (y : ι → ℝ) : eval y p = score t (fun i => 1 + eval y (D i)^n) := by
    simp [p,score,f,map_ofNat]
  have ho (y : ι → ℝ) (i : K) : 1 ≤ 1 + eval y (D i)^n :=
    le_add_of_nonneg_right (pow_nonneg (hn i y) _)
  refine ⟨p,fun y hy => ?_,fun y hy => ?_⟩ <;> rw [he]
  · obtain ⟨i,hi,h'⟩ := Set.mem_iUnion₂.mp (ht hy)
    exact high (ho y) hi (by linarith [pow_le_one₀ (hn i y) (le_of_lt h') (n := n)])
  apply low (ho y)
  intro i _
  linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (hm i y hy) n]

end Stability.Separation
