import Stability.AppendixB.FiveEscape
import Stability.AppendixB.FiveRows
import Stability.AppendixB.FiveProgramMass

/-!
# Uniform smallness of excursions for arrays with finite rows

At a candidate resonance N the fourth power of j(N) r is at most
48 r². This bound is independent of the array, of the initial phases
and of the initial amplitude of the second rotator.
-/

noncomputable section
namespace Stability.Five
open Plane Set Filter Real Topology Program

variable {k e n : ℕ} {r u C ε : ℝ}

theorem small_rows (h : FiniteRows e) (k J : ℕ) :
    ∃ B, ∀ n, active k e n → B < n → J < row n := by
  have hf : (⋃ j ∈ Set.Iic J, {n | active k e n ∧ row n = j+1}).Finite :=
    (Set.finite_Iic J).biUnion (fun j _ => (rows k e).mp h j)
  obtain ⟨B,hB⟩ := hf.bddAbove
  refine ⟨B,fun n hn hb => ?_⟩
  by_contra! hj
  have hp := row_pos n
  exact hb.not_ge (hB (mem_iUnion₂.mpr ⟨row n-1,by exact Nat.sub_le _ _ |>.trans hj,hn,
    by omega⟩))

theorem row_four (hn : 0 < n) : (row n)^4 ≤ 16*n := by
  by_cases hj : row n ≤ 1
  · exact (Nat.pow_le_pow_left hj 4).trans (by norm_num; omega)
  calc
    _ ≤ (2*(row n - 1))^4 := Nat.pow_le_pow_left (by omega) _
    _ = 16*(row n-1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (row_bound hn).le

theorem resonance_small (hn : 0 < n) (hr : (n:ℝ)*r^2 ≤ 3) :
    ((row n : ℝ)*r)^4 ≤ 48*r^2 := by
  have h : (row n : ℝ)^4 ≤ 16*n := by exact_mod_cast row_four hn
  rw [mul_pow]
  calc
    _ ≤ (16*n) * r^4 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (16*r^2)*((n:ℝ)*r^2) := by ring
    _ ≤ 16*r^2*3 := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

theorem coeff_small (hn : 2 ≤ n) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    amplitude k e n * r^n ≤ r^2 := by
  have h : amplitude k e n ≤ 1 := by
    unfold amplitude
    split
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    · norm_num
  exact (mul_le_of_le_one_left (by positivity) h).trans
    (pow_le_pow_of_le_one hr hr' hn)

theorem times_error (hC : 0 ≤ C) (hu : u ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hn : 2 ≤ n) :
    (row n:ℝ) * (C * (u*r + (1+row n)*(amplitude k e n*r^n))) ≤
      C * ((row n:ℝ)*r + 2*((row n:ℝ)*r)^2) := by
  have hj : (1:ℝ) ≤ row n := by exact_mod_cast (show 1 ≤ row n from row_pos n)
  rw [mul_left_comm,mul_add (row n:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hC
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr hu) (by positivity)) ?_
  calc
    _ ≤ (row n:ℝ) * ((1+row n)*r^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (coeff_small hn hr hr') (by positivity)) (by positivity)
    _ ≤ (row n:ℝ) * ((2*row n)*r^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The same radius works for every solution and every time interval. -/
theorem small_excursions (h : FiniteRows e) (k : ℕ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r u : ℝ, 0 < r → r < δ → 0 < u → u ≤ 1 →
      ∀ n : ℕ, 1 ≤ (n:ℝ)*r^2 → (n:ℝ)*r^2 ≤ 3 →
      ∀ (y : ℝ → ℝ) (a : ℝ), ContinuousOn y (Ici 0) →
        IntervalEstimate y (g u) (row n) (amplitude k e n*r^n*a)
          (C*(u*r + (1+row n)*(amplitude k e n*r^n))) →
        ∀ t ≥ 0, |y t - y 0| < ε := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (3*π/ε)
  obtain ⟨B,hB⟩ := small_rows h k J
  have hz : ∀ᶠ z : ℝ in 𝓝 0, C*(z+2*z^2) < π :=
    (show Continuous (fun z : ℝ => C*(z+2*z^2)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using pi_pos))
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp hz
  have hw : ∀ᶠ s : ℝ in 𝓝 0,
      s < 1 ∧ (B+2:ℝ)*s^2 < 1 ∧ 48*s^2 < η^4 ∧ C*s < ε := by
    have hf (a b : ℝ) (hb : 0 < b) : ∀ᶠ s : ℝ in 𝓝 0, a*s^2 < b :=
      (show Continuous (fun s : ℝ => a*s^2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa))
    exact (gt_mem_nhds zero_lt_one).and ((hf _ _ zero_lt_one).and
      ((hf _ _ (by positivity)).and ((continuous_const.mul continuous_id).continuousAt.eventually
        (gt_mem_nhds (by simpa)))))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hw
  refine ⟨δ,hδ,?_⟩
  intro r u hr hs hu hu' n hn hn' y a hy he t ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hδ' (y := r) (by simpa [Real.dist_eq,abs_of_pos hr] using hs)
  have hN : B+2 < n := by
    by_contra! hle
    have hrn : (n:ℝ) ≤ B+2 := by exact_mod_cast hle
    linarith [mul_le_mul_of_nonneg_right hrn (sq_nonneg r)]
  by_cases ha : active k e n
  · have hp : 0 < (row n : ℝ) := by exact_mod_cast row_pos _
    have hz' : (row n:ℝ)*r < η := by
      by_contra! hle
      exact ((resonance_small (by omega : 0 < n) hn').trans_lt h₃).not_ge
        (pow_le_pow_left₀ hη.le hle 4)
    have hsmall := hη' (y := (row n:ℝ)*r)
      (by simpa [Real.dist_eq,abs_of_pos hr] using hz')
    have hb := (times_error (k := k) (e := e) hC hu' hr.le h₁.le (by omega : 2 ≤ n)).trans_lt hsmall
    have hv := he.barrier hy (fun t ht => (g_pos hu ht).le) hp
      ((lt_div_iff₀' hp).mpr hb) ht
    have hj : (J : ℝ) < row n := by exact_mod_cast hB n ha (by omega)
    exact hv.trans ((div_lt_iff₀ hp).mpr ((div_lt_iff₀' hε).mp (hJ.trans hj)))
  · have hv : amplitude k e n = 0 := by simp [amplitude,ha]
    rw [hv,zero_mul,zero_mul,mul_zero,add_zero] at he
    exact (he.inactive (by positivity) ht).trans_lt
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le hu') hC).trans_lt h₄)

end Stability.Five
