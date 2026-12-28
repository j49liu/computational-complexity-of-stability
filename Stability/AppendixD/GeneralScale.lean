import Stability.AppendixD.GeneralStep
import Stability.AppendixD.SmallParameter

/-! # Parameter estimates for the general radial construction

The one-turn error divided by s^(2m+9) is a polynomial vanishing
at zero. We factor the identity before taking a limit, so no division
by the vanishing scale is needed. -/

noncomputable section
namespace Stability.Isolation.ClockTime
open Filter Topology

namespace GeneralScale
variable {m r : ℕ} {A w C s : ℝ}

def damping (m : ℕ) (s : ℝ) := s^(2*m+8)
def noise (m : ℕ) (s : ℝ) := damping m s * s^3

def drift (m r : ℕ) (A w s : ℝ) :=
  8*s^r*(A*densityBound m s w + damping m s*(A^2+s) + noise m s)

def variation (m r : ℕ) (A w s : ℝ) :=
  8*A*s^r*(A*densityBound m s w + damping m s*(A^2+s) + noise m s)

theorem variation_eq (m r : ℕ) (A w s : ℝ) :
    variation m r A w s = A * drift m r A w s := by
  unfold variation drift
  ring

theorem drift_limit (m r : ℕ) (A w : ℝ) :
    Tendsto (drift m r A w) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (drift m r A w) := by unfold drift densityBound noise damping; fun_prop
  have hz : drift m r A w 0 = 0 := by
    simp [drift,densityBound,noise,damping]
  simpa only [hz] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0) |>.tendsto

private def factorR (m r : ℕ) (A w s : ℝ) :=
  8*A*s^r*(A*w + s^m*(A^2+s) + s^m*s^3)

private theorem factor_variation (m r : ℕ) (A w s : ℝ) :
    variation m r A w s = s^(m+8) * factorR m r A w s := by
  unfold variation densityBound noise damping factorR
  rw [show s^(2*m+8) = s^(m+8)*s^m by rw [← pow_add]; congr 1; omega]
  ring

private def factorCost (m r : ℕ) (A w s : ℝ) :=
  factorR m r A w s*w + A*(2*w*(8*(w+s^m*s^3))) + s^m*(2*A*factorR m r A w s)

private theorem factor_cost (m r : ℕ) (A w s : ℝ) :
    cost (densityBound m s w) (noise m s) A (variation m r A w s) (damping m s) =
      noise m s + (s^(m+8))^2 * factorCost m r A w s := by
  rw [factor_variation]
  unfold cost densityBound noise damping factorCost
  rw [show s^(2*m+8) = s^(m+8)*s^m by rw [← pow_add]; congr 1; omega]
  ring

private def normalizedError (m r : ℕ) (A w C s : ℝ) :=
  A*C*s^3 + 8*(s^2+s^7*factorCost m r A w s)

private theorem factor_error (m r : ℕ) (A w C s : ℝ) :
    A*remainder m s C +
      8*cost (densityBound m s w) (noise m s) A (variation m r A w s) (damping m s) =
    damping m s*s * normalizedError m r A w C s := by
  rw [factor_cost]
  unfold remainder noise damping normalizedError
  rw [show 2*m+12 = 2*m+8+4 by omega,pow_add s (2*m+8) 4,
    ← pow_mul,show (m+8)*2 = 2*m+8+8 by omega,pow_add s (2*m+8) 8]
  ring

theorem cost_estimate (m r : ℕ) (A w C : ℝ) :
    ∀ᶠ s in 𝓝[>] 0, A*remainder m s C +
      8*cost (densityBound m s w) (noise m s) A (variation m r A w s) (damping m s) ≤
        height m s*s := by
  have hc : Continuous (normalizedError m r A w C) := by
    unfold normalizedError factorCost factorR
    fun_prop
  have ht : normalizedError m r A w C 0 < κ := by simpa [normalizedError] using κ_pos
  filter_upwards [self_mem_nhdsWithin, hc.continuousWithinAt.eventually (gt_mem_nhds ht)] with s hs he
  change 0 < s at hs
  change normalizedError m r A w C s < κ at he
  rw [factor_error,show height m s*s = damping m s*s*κ by unfold height damping; ring]
  exact mul_le_mul_of_nonneg_left he.le (by unfold damping; positivity)


theorem noise_density (m : ℕ) (hw : 1 ≤ w) (hs : 0 < s) (hu : s ≤ 1) :
    noise m s ≤ densityBound m s w := by
  rw [noise,damping,densityBound,← pow_add]
  exact (pow_le_pow_of_le_one hs.le hu (by omega : m+8 ≤ 2*m+8+3)).trans
    (le_mul_of_one_le_left (by positivity) hw)

theorem noise_height (m : ℕ) :
    ∀ᶠ s in 𝓝[>] 0, noise m s ≤ height m s*s/1024 := by
  have h : Tendsto (fun s : ℝ => s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Set.Ioi 0) |>.tendsto).pow 2
  have he : 0 < κ/1024 := div_pos κ_pos (by norm_num)
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds he)] with s hs hs'
  change 0 < s at hs
  change s^2 < κ/1024 at hs'
  unfold noise damping height
  apply le_trans (le_of_eq (show s^(2*m+8)*s^3 = s^(2*m+8)*s*s^2 by ring))
  exact (mul_le_mul_of_nonneg_left hs'.le (by positivity : 0 ≤ s^(2*m+8)*s)).trans_eq
    (by ring)

structure Ready (m r : ℕ) (A w C s : ℝ) : Prop where
  pos : 0 < s
  unit : s ≤ 1
  radial : A*remainder m s C +
    8*cost (densityBound m s w) (noise m s) A (variation m r A w s) (damping m s) ≤ height m s*s
  phase : noise m s ≤ densityBound m s w
  correction : noise m s ≤ height m s*s/1024
  move : drift m r A w s ≤ 1

theorem eventually_ready (m r : ℕ) (A C : ℝ) (hw : 1 ≤ w) :
    ∀ᶠ s in 𝓝[>] 0, Ready m r A w C s := by
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1),
    cost_estimate m r A w C,noise_height m,
    (drift_limit m r A w).eventually (gt_mem_nhds zero_lt_one)] with s hs hu he hp hd
  exact ⟨hs,hu.2.le,he,noise_density _ hw hs hu.2.le,hp,le_of_lt hd⟩

theorem ready_atTop (m r : ℕ) (A C : ℝ) (hw : 1 ≤ w) :
    ∀ᶠ T : ℝ in atTop, Ready m r A w C T⁻¹ :=
  tendsto_inv_atTop_nhdsGT_zero.eventually (eventually_ready m r A C hw)

end GeneralScale
end Stability.Isolation.ClockTime
