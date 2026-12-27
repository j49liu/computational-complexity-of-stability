import Stability.Section02.LocalChart
import Stability.Section02.Tails

/-! # Translating the two cutoff conventions

The manuscript asks for strict bounds on each infinite coordinate tail
past degree m. The auxiliary Euler routines use weak bounds on arbitrary
finite sums of vector norms from degree N onward. One additional bit in
one direction and n+2 additional bits in the other suffice. -/
noncomputable section
namespace Stability.LocalTaylor
open Plane Pad Power Filter Taylor
variable {n m j : ℕ} {r : ℝ} {A : Multi n → Space n}

def StrictTail (A : Multi n → Space n) (r : ℝ) (j m : ℕ) :=
  ∀ i, Summable (tailTerm A i r m) ∧
    (∑' k, tailTerm A i r m k) < 1 / (2:ℝ)^j

theorem Tail.strict (h : Tail A r (j+1) m) (hr : 0 ≤ r) : StrictTail A r j m := by
  intro i
  have hb (s : Finset (Multi n)) :
      ∑ k ∈ s, tailTerm A i r m k ≤ (1:ℝ)/2^(j+1) := by
    simp only [tailTerm,← Finset.sum_filter]
    refine le_trans ?_ (h (s.filter fun k => m < degree k)
      (fun k hk => (Finset.mem_filter.mp hk).2.le))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (component_le _ _) (pow_nonneg hr _)
  have hs : Summable (tailTerm A i r m) :=
    summable_of_sum_le (fun k => by unfold tailTerm; split <;> positivity) hb
  exact ⟨hs,(le_of_tendsto hs.hasSum (Eventually.of_forall hb)).trans_lt
    (one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) (by omega)))⟩

private theorem norm_component_sum (x : Space n) :
    ‖x‖ ≤ ∑ i : Axis n, |component i x| := by
  have h (i : Axis n) : |component i x| ≤ ∑ j, |component j x| :=
    Finset.single_le_sum (f := fun j => |component j x|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  rw [Prod.norm_def]
  exact max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => h (.inl i)))
    ((pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => h (.inr i)))

theorem StrictTail.vector (h : StrictTail A r (j+(n+2)) m) (hr : 0 ≤ r) :
    Tail A r j (m+1) := by
  intro s hs
  have hv (i : Axis n) : ∑ k ∈ s, tailTerm A i r m k ≤ 1 / (2:ℝ)^(j+(n+2)) :=
    ((h i).1.sum_le_tsum s (fun _ _ => by unfold tailTerm; split <;> positivity)).trans
      (h i).2.le
  have hb : ∑ i : Axis n, ∑ k ∈ s, tailTerm A i r m k ≤ 1 / (2:ℝ)^j := by
    refine (Finset.sum_le_sum (fun i _ => hv i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      nsmul_eq_mul,pow_add,← mul_div_assoc,mul_one]
    have hc : ((2+n : ℕ) : ℝ) ≤ 2^(n+2) := by
      rw [Nat.add_comm 2 n]
      exact_mod_cast (Nat.lt_two_pow_self (n := n+2)).le
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [Finset.sum_comm] at hb
  refine (Finset.sum_le_sum (fun k hk => ?_)).trans hb
  simp only [tailTerm,ite_eq_left (show m < degree k from hs k hk),← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_component_sum _) (pow_nonneg hr _)

theorem Tail.down {s : ℝ} (h : Tail A r j m) (hs : 0 ≤ s) (hle : s ≤ r) :
    Tail A s j m := by
  intro t ht
  refine (Finset.sum_le_sum (fun _ _ => ?_)).trans (h t ht)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hle _) (norm_nonneg _)

theorem Name.component_cutoff {p : Program n} {e u : ℕ} {F : Space n → Space n}
    (h : Name p e A F) (hu : rat u < radius e) (j : ℕ) :
    ∃ m, p.cutoff e.unpair.2 u (j+1) m ∧
      ∀ m', p.cutoff e.unpair.2 u (j+1) m' → StrictTail A (rat u) j m' := by
  obtain ⟨m,hm⟩ := h.stop u hu (j+1) (by omega)
  exact ⟨m,hm,fun _ h' => (h.tail u hu (j+1) (by omega) _ h').strict (rat_pos u).le⟩

end Stability.LocalTaylor
