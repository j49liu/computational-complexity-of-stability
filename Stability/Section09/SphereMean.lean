import Stability.Section09.ProductBlock
import Stability.Section09.Limits

/-! # The negative mean estimate on the single sphere -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

namespace Rotor
variable (A : Rotor N H)

open HGAS.Dynamics

def net (x : sphere N H) := weight x.val ^ 2 * (A.observe x.val - 2)

theorem net_cont : Continuous A.net :=
  ((weight_form.contDiff.continuous.comp continuous_subtype_val).pow 2).mul
    ((A.observe_form.contDiff.continuous.comp continuous_subtype_val).sub continuous_const)

variable {A : Rotor N H} {e : ℕ} {ϕ : Flow ℝ (sphere N H)} {x : sphere N H}

theorem mean_negative (hf : Generates ϕ (A.vector e)) (hw : 0 < weight x.val)
    (hq : 0 < ratio x.val) (hm : ¬Missing e (ratio x.val)) :
    limsup (fun T => total (score (fun t => weight (ϕ t x).val)
      (fun t => A.observe (ϕ t x).val)) T / T) atTop ≤ -3 := by
  apply block_limsup ϕ x A.net_cont
  intro d hd
  have hn : Nonempty (level N H (ratio x.val)) := by
    obtain ⟨y,hy⟩ := some_limit ϕ x
    obtain ⟨hb,he⟩ := limit_copy hf hw hy
    have hb' : Balanced y.val := by simpa using hb 0
    exact ⟨chart y.val,hb'.product,he⟩
  obtain ⟨T,hT,h⟩ := A.core.block hq hm hd
  refine ⟨T,hT,negative_near_limits (continuous_orbitIntegral _ _ _) ?_⟩
  intro y hy
  obtain ⟨hb,he⟩ := limit_copy hf hw hy
  have hp := (A.path_of_flow hf y).project hb
  refine lt_of_eq_of_lt ?_ (h _ hp (by simpa using he))
  apply intervalIntegral.integral_congr
  intro t _
  change weight (ϕ t y).val ^ 2 * (A.observe (ϕ t y).val - 2) - d =
    A.core.R (chart (ϕ t y).val) - 2 - d
  rw [(hb t).one,one_pow,one_mul,A.observe_eq (hb t)]

end Rotor

end Angular
end Stability.Reward

