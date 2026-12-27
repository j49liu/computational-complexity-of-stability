import Stability.Section09.Square
import Stability.Section09.SLL.HGAS.Dynamics.CompactlySupportedFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Restricting the ambient dynamics to a compact invariant set -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]

def Generates {S : Set E} (ϕ : Flow ℝ S) (F : E → E) :=
  ∀ (x : S) t, HasDerivAt (fun s => (ϕ s x).val) (F (ϕ t x).val) t

theorem flow_on {S : Set E} (hc : IsCompact S) {F : E → E} (hF : ContDiff ℝ 1 F)
    (hinv : ∀ (v : ℝ → E) (w : ℝ → ℝ), v 0 ∈ S → Continuous w →
      (∀ t, HasDerivAt v (w t • F (v t)) t) → ∀ t, v t ∈ S) :
    ∃ ϕ : Flow ℝ S, Generates ϕ F := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:E)).mp hc.isBounded
  let b : ContDiffBump (0:E) := ⟨max R 1,max R 1 + 1,by positivity,by linarith⟩
  have hb (x : E) (hx : x ∈ S) : b x = 1 :=
    b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx))
  let G := (b : E → ℝ) • F
  have hg : ContDiff ℝ 1 G := (b.contDiff (n := 1)).smul hF
  have hs : HasCompactSupport G := b.hasCompactSupport.smul_right
  let ψ := compactlySupportedContDiffFlow G hg hs
  have hd (x : E) (t : ℝ) : HasDerivAt (fun s => ψ s x) (G (ψ t x)) t :=
    compactlySupportedContDiffFlow_isIntegralCurve _ hg hs x t
  have hi : IsInvariant ψ S := by
    intro t x hx
    exact hinv (fun s => ψ s x) (fun s => b (ψ s x)) (by simpa using hx)
      (b.continuous.comp (ψ.continuous continuous_id continuous_const)) (hd x) t
  refine ⟨ψ.restrict hi,fun x t => (hd x t).congr_deriv ?_⟩
  change b (ψ t x) • F (ψ t x) = F (ψ t x)
  rw [hb _ (hi t x.property),one_smul]

variable [Fintype ι]

theorem norm_sq_bound (x : Vec ι) : ‖x‖^2 ≤ size x := by
  apply le_of_le_of_eq _ (Real.sq_sqrt (size_nonneg x))
  refine pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr ?_) 2
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_size _ _)

theorem compact_size (C : ℝ) : IsCompact {x : Vec ι | size x = C} := by
  refine (isCompact_closedBall (0 : Vec ι) (Real.sqrt C)).of_isClosed_subset
    (isClosed_eq size_continuous continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le ((norm_sq_bound x).trans_eq hx)

end Stability.Reward

