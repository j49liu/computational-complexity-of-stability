import Stability.Section09.ProductPath
import Stability.Section09.TypicalFlow

/-! # The upper bound for all invariant probabilities on the specified level -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

open Rates.Universal

def Missing (e : ℕ) (q : ℝ) := ∃ j, ¬ U e j ∧ q = scale j

namespace Setup
variable {N H : ℕ} (C : Setup N H)

theorem invariant_bound {e : ℕ} {q : ℝ} (hq : 0 < q) (hm : ¬Missing e q)
    (ϕ : Flow ℝ (level N H q)) (hϕ : Generates ϕ (C.Z e (C.β e)))
    (μ : InvariantProbabilityMeasure ϕ) :
    (∫ v, C.R v.val ∂(μ.measure : Measure (level N H q))) ≤ -1 := by
  let _ : CompactSpace (level N H q) := isCompact_iff_compactSpace.mp (level_compact _)
  have h (x : level N H q) : C.Path e (fun t => (ϕ t x).val) :=
    ⟨fun t => (ϕ t x).property.1,hϕ x⟩
  have hl (x : level N H q) : label (ϕ 0 x).val = q := (ϕ 0 x).property.2
  refine test_invariant ϕ (C.r_form.contDiff.continuous.comp continuous_subtype_val)
    (C.w_form.contDiff.continuous.comp continuous_subtype_val)
    ((C.g_cont (C.β e)).comp continuous_subtype_val) (fun x => C.nonnegative _)
    (fun x hr _ => ?_) (fun x hr hv ht => ?_) μ
  · have hp := (h x).positive (hq.trans_eq (hl x).symm) (by simpa using hr)
    simpa using hp
  · apply hm
    rw [← hl x]
    exact ((h x).select (hq.trans_eq (hl x).symm) (by simpa using hr)
      (hv.map continuous_subtype_val) ht).1

end Setup
end Stability.Reward
