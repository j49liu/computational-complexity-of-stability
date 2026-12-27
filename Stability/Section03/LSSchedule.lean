import Stability.Section03.LSDrivenSlot

/-! Consecutive slots partition the turn. Their common endpoints lie
outside the smaller open neighborhoods used for the tails. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set MeasureTheory intervalIntegral

def cut (n i : ℕ) := if i < n then 2 * arctan (2*i) else c
def center {n : ℕ} (i : Fin n) := 2 * arctan (2*(i.val:ℝ)+1)

theorem rational_center {n : ℕ} (i : Fin n) :
    ∃ q r : ℚ, cos (center i) = q ∧ sin (center i) = r := by
  let q : ℚ := 2*(i.val:ℚ)+1
  refine ⟨2*(1/(1+q^2))-1,2*q/(1+q^2),?_⟩
  have hc : center i = 2*arctan (q:ℝ) := by simp [center,q]
  rw [hc,cos_two_mul,cos_sq_arctan,sin_two_mul,sin_arctan,cos_arctan]
  push_cast
  refine ⟨rfl,?_⟩
  rw [← mul_div_assoc (2:ℝ) (q:ℝ),div_mul_div_comm,← sq,Real.sq_sqrt (by positivity),mul_one]

theorem cut_zero {n : ℕ} (hn : 0 < n) : cut n 0 = 0 := by simp [cut,hn]

@[simp] theorem cut_last (n : ℕ) : cut n n = c := by simp [cut]

theorem cut_mono (n : ℕ) : Monotone (cut n) := by
  intro i j h
  unfold cut
  split_ifs with hi hj hj
  · exact mul_le_mul_of_nonneg_left (arctan_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) (by norm_num)
  · unfold c; linarith [arctan_lt_pi_div_two (2*(i:ℝ)),pi_pos]
  · omega
  · exact le_rfl

theorem cut_mem {n : ℕ} (i : Fin n) :
    0 ≤ cut n i ∧ cut n i < center i ∧ center i < cut n (i.val+1) ∧
      cut n (i.val+1) ≤ c := by
  have lo := cut_mono n (Nat.zero_le i.val)
  rw [cut_zero (Nat.zero_lt_of_lt i.isLt)] at lo
  have hi := cut_mono n (Nat.succ_le_of_lt i.isLt)
  rw [cut_last] at hi
  refine ⟨lo,?_,?_,hi⟩
  · simp only [cut,i.isLt,ite_true,center]
    exact mul_lt_mul_of_pos_left (arctan_strictMono (by linarith)) (by norm_num)
  · unfold cut center
    split
    · exact mul_lt_mul_of_pos_left (arctan_strictMono (by push_cast; linarith)) (by norm_num)
    · unfold c; linarith [arctan_lt_pi_div_two (2*(i.val:ℝ)+1),pi_pos]

variable {n : ℕ}

theorem individual (i : Fin n) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 0 < T → ∀ N : ℕ,
      (∀ θ ∈ Icc 0 c \ Ioo (cut n i) (cut n (i.val+1)),
        kernel T N (center i) θ ≤ A/T^N) ∧
      let r := remaining (kernel T N (center i)) (cut n (i.val+1)) (cut n i)
      r ≤ c ∧ c - r ≤ A/T^N := by
  obtain ⟨ha,h₁,h₂,hb⟩ := cut_mem i
  obtain ⟨l,hl,hl'⟩ := exists_between h₁
  obtain ⟨u,hu,hu'⟩ := exists_between h₂
  obtain ⟨B,hB,hk⟩ := kernel_tail (ha.trans_lt hl) hl' hu (hu'.trans_le hb)
  obtain ⟨C,hC,hd⟩ := slot_duration (ha.trans_lt hl) hl' hu (hu'.trans_le hb)
  refine ⟨B+C,by positivity,fun T hT N => ⟨?_,?_,?_⟩⟩
  · intro θ hθ
    exact (hk θ ⟨hθ.1,fun h => hθ.2 ⟨hl.trans h.1,h.2.trans hu'⟩⟩ T hT N).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have he := kernel_integral hT N (center i)
    unfold remaining c
    apply le_trans _ he.le
    exact intervalIntegral.integral_mono_interval ha (h₁.trans h₂).le hb
      (Eventually.of_forall fun _ => (kernel_pos hT).le)
      ((kernel_continuous hT N (center i)).intervalIntegrable _ _)
  · have hv : remaining (kernel T N (center i)) u l ≤
        remaining (kernel T N (center i)) (cut n (i.val+1)) (cut n i) :=
      intervalIntegral.integral_mono_interval hl.le (hl'.trans hu).le hu'.le
        (Eventually.of_forall fun _ => (kernel_pos hT).le)
        ((kernel_continuous hT N (center i)).intervalIntegrable _ _)
    exact (sub_le_sub_left hv c).trans (((hd T hT N).2.2).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity)))

theorem schedule (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 < T → ∀ N : ℕ, ∀ i : Fin n,
      (∀ θ ∈ Icc (cut n i) (cut n (i.val+1)), ∀ j : Fin n, j ≠ i →
        kernel T N (center j) θ ≤ A/T^N) ∧
      let r := remaining (kernel T N (center i)) (cut n (i.val+1)) (cut n i)
      r ≤ c ∧ c - r ≤ A/T^N := by
  choose B hB hk using (fun i : Fin n => individual i)
  have le (i : Fin n) : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (f := B) (fun j _ => (hB j).le) (Finset.mem_univ i)
  refine ⟨∑ j, B j,Finset.sum_nonneg (fun j _ => (hB j).le),fun T hT N i =>
    ⟨?_,(hk i T hT N).2.1,((hk i T hT N).2.2).trans
      (div_le_div_of_nonneg_right (le i) (by positivity))⟩⟩
  intro θ hθ j hj
  apply le_trans _ (div_le_div_of_nonneg_right (le j) (by positivity))
  apply (hk j T hT N).1
  refine ⟨⟨(cut_mem i).1.trans hθ.1,hθ.2.trans (cut_mem i).2.2.2⟩,fun he => ?_⟩
  rcases lt_or_gt_of_ne hj with hj|hj
  · exact he.2.not_ge ((cut_mono n (Nat.succ_le_of_lt hj)).trans hθ.1)
  · exact he.1.not_ge (hθ.2.trans (cut_mono n (Nat.succ_le_of_lt hj)))

end Stability.Pulses.Word
