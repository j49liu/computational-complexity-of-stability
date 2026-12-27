import Stability.AppendixC.SlitRank
import Stability.AppendixC.SlitBounds

/-! # Independence on any set with unbounded complement

A translate of each coefficient row satisfies the binomial recurrence.
The first nonzero row therefore forces an eventually nonzero family.
No growth condition on the formal coefficients is required. -/

noncomputable section
namespace Stability.Slit.Interpolation
open Filter Topology Finset

def rate (j : ℕ) : ℚ := ((j:ℚ)/(j+1)^2)^2

theorem rate_real (j : ℕ) : (rate j : ℝ) = ((j:ℝ)/(j+1)^2)^2 := by
  simp [rate]

theorem rate_strength (j : ℕ) : (rate j : ℝ) = strength (1/(1+j)) := by
  rw [rate_real,strength]
  field_simp
  ring

theorem rate_pos {j : ℕ} (hj : 0 < j) : 0 < (rate j : ℝ) := by
  rw [rate_real]
  positivity

theorem rate_lt {i j : ℕ} (hi : 0 < i) (hj : i < j) : (rate j : ℝ) < rate i := by
  rw [rate_real,rate_real]
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₂ : (i:ℝ) < j := by exact_mod_cast hj
  have h₃ : 0 < ((j:ℝ)-i)*(i*j-1) := by
    exact mul_pos (sub_pos.mpr h₂) (by nlinarith)
  gcongr ?_ ^ 2
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

def ratio (i j : ℕ) : ℝ := (rate (i+j) : ℝ) / rate i

theorem ratio_decay {i : ℕ} (hi : 0 < i) :
    Tendsto (fun j : ℕ => ((j:ℝ)+1)*ratio i j) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (rate i : ℝ)
  rw [zero_div] at ht
  have hp := rate_pos hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact .of_forall fun j => mul_nonneg (by positivity)
      (div_nonneg (rate_pos (show 0 < i+j by omega)).le hp.le)
  refine .of_forall ?_
  intro j
  unfold ratio
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [rate_real]
  have hb : ((i+j:ℕ):ℝ) / (((i+j:ℕ):ℝ)+1)^2 ≤ 1 / ((j:ℝ)+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [show (0:ℝ) ≤ i * (j:ℝ) by positivity]
  calc
    _ ≤ ((j:ℝ)+1) * (1 / ((j:ℝ)+1))^2 := by gcongr
    _ = _ := by field_simp

def scaled (v : ℕ → ℝ) (i j : ℕ) := v (i+j) * j.factorial / (rate i : ℝ)^j

theorem scaled_entry (v : ℕ → ℝ) {i j m : ℕ} (hi : 0 < i) (hj : j ≤ m) :
    scaled v i j * entry (ratio i) m j =
      v (i+j) * ((rate (i+j) : ℝ)^(m-j) / (m-j).factorial) *
        (m.factorial / (rate i : ℝ)^m) := by
  have he : (m.factorial:ℝ) = (m.choose j:ℝ) * j.factorial * (m-j).factorial :=
    by exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
  have hp := rate_pos hi
  have hf : (0:ℝ) < (m-j).factorial := by exact_mod_cast Nat.factorial_pos _
  have hr : (rate i : ℝ)^m = (rate i : ℝ)^j * (rate i : ℝ)^(m-j) := by
    rw [← pow_add,Nat.add_sub_of_le hj]
  rw [scaled,entry,ratio,he,hr,div_pow]
  field_simp

theorem row_independence {v : ℕ → ℝ} (hv : v 0 = 0) (hn : ∃ n, v n ≠ 0)
    (he : ∀ᶠ m in atTop, ∑ j ∈ range (m+1),
      v j * ((rate j : ℝ)^(m-j) / (m-j).factorial) = 0) :
    ∀ᶠ m in atTop, v m ≠ 0 := by
  classical
  let i := Nat.find hn
  have hu : v i ≠ 0 := Nat.find_spec hn
  have hi : 0 < i := Nat.pos_of_ne_zero (by intro e; exact hu (e ▸ hv))
  have hp := rate_pos hi
  have hr : ∀ᶠ m in atTop, ∑ j ∈ range (m+1), scaled v i j * entry (ratio i) m j = 0 := by
    filter_upwards [(tendsto_add_atTop_nat i).eventually he] with m hm
    rw [add_comm m i, add_assoc i m 1,sum_range_add] at hm
    rw [sum_eq_zero (s := range i) (fun j hj => by
      rw [not_ne_iff.mp (Nat.find_min hn (mem_range.mp hj)),zero_mul]),zero_add] at hm
    calc
      _ = (∑ j ∈ range (m+1), v (i+j) * ((rate (i+j) : ℝ)^(i+m-(i+j)) /
          (i+m-(i+j)).factorial)) * (m.factorial / (rate i : ℝ)^m) := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro j hj
        rw [Nat.add_sub_add_left]
        exact scaled_entry v hi (Nat.le_of_lt_succ (mem_range.mp hj))
      _ = 0 := by rw [hm, zero_mul]
  have hs := obstruction (fun j => div_pos (rate_pos (show 0 < i+j by omega)) hp)
    (fun j hj => (div_lt_one hp).mpr (rate_lt hi (show i < i+j by omega)))
    (by simp [hp.ne']) (ratio_decay hi) (by simpa [scaled] using hu) hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  filter_upwards [eventually_ge_atTop (i+N)] with m hm
  intro h
  exact hN (m-i) (by omega) (by simp [scaled,Nat.add_sub_of_le (show i ≤ m by omega),h])

end Stability.Slit.Interpolation

