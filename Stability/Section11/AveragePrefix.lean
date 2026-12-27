import Stability.Section11.AverageTruncation
import Stability.Section02.Tests

/-! # Local remainder estimate for the indexed Taylor decoder

The finite prefix may contain some terms of degree greater than m.
Every omitted term has degree at least m+1, which is the only property
needed for the Lyapunov inequalities. -/
noncomputable section
namespace Stability.Average
open Plane Pad Power Finset Filter Topology Asymptotics

variable {n e : ℕ} {F : Space n → Space n} {A : Multi n → Space n}

def truncated (A : Multi n → Space n) (m : ℕ) (x : Space n) :=
  ∑ k ∈ range (cut n (m+1)), Power.term A x k

theorem prefix_error (h : ExactName (decoder n) e A F) (m : ℕ) :
    (fun x => F x - truncated A m x) =O[𝓝 0] fun x => ‖x‖^(m+1) := by
  obtain ⟨N,hN⟩ := h.stop 1 1 one_pos
  let c := ∑ k ∈ range (cut n N), weight A 1 k
  apply isBigO_iff.mpr
  refine ⟨c+1,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:Space n) zero_lt_one] with x hx
  have hx' : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
  apply le_of_tendsto (((h.series x).sub_const _).norm)
  filter_upwards [eventually_ge_atTop (cut n N),eventually_ge_atTop (cut n (m+1))] with j hj hj'
  have hw : ∑ k ∈ range j, weight A 1 k ≤ c+1 := by
    rw [← sum_range_add_sum_Ico _ hj]
    exact add_le_add le_rfl ((Power.interval (h.tail _ _ one_pos _ hN) j).trans (by norm_num))
  have hw' : ∑ k ∈ Ico (cut n (m+1)) j, weight A 1 k ≤ c+1 := by
    rw [← sum_range_add_sum_Ico _ hj'] at hw
    exact (le_add_of_nonneg_left (by unfold weight; positivity)).trans hw
  rw [truncated,← sum_Ico_eq_sub _ hj',Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖^(m+1))]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hw' (by positivity)))
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  rw [Power.term,weight,norm_smul,Real.norm_eq_abs,Nat.cast_one,one_pow,one_mul,mul_comm ‖A _‖]
  exact mul_le_mul_of_nonneg_right ((abs_mono _ le_rfl).trans
    (pow_le_pow_of_le_one (norm_nonneg x) hx' (cut_le n _ _ (mem_Ico.mp hk).1))) (norm_nonneg _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → ℝ} {f g : E → E} {m : ℕ} {a : ℝ}

theorem change_field (hu : AnalyticAt ℝ U 0) (ha : 0 < a) (hb : Bounds U f a m)
    (he : (fun x => f x - g x) =O[𝓝 0] fun x => ‖x‖^(m+1)) :
    Bounds U g (a/2) m := by
  have hs : (fun x => slope U f x - slope U g x) =O[𝓝 0] fun x => ‖x‖^(m+1) := by
    have h := (hu.fderiv.continuousAt.tendsto.isBigO_one ℝ).norm_left.mul he.norm_left
    simp only [one_mul] at h
    refine IsBigO.trans ?_ h
    apply isBigO_of_le
    intro x
    rw [slope,slope,← map_sub,Real.norm_of_nonneg (by positivity :
      0 ≤ ‖fderiv ℝ U x‖ * ‖f x - g x‖)]
    exact (fderiv ℝ U x).le_opNorm _
  obtain ⟨h₁,h₂⟩ := eventually_and.mp hb
  refine eventually_and.mpr ⟨?_,half_bound ha h₂ ?_⟩
  · filter_upwards [h₁] with x hx
    exact (mul_le_mul_of_nonneg_right (half_le_self ha.le) (by positivity)).trans hx
  · apply hs.neg_left.congr' _ (.refl _ _)
    exact Eventually.of_forall fun x => by ring

end Stability.Average
