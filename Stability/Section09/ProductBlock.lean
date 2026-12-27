import Stability.Section09.RewardLemma
import Stability.Section09.BlockMean

/-! # Uniform finite-horizon reward bounds on the fixed product level -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

open Plane

namespace Setup
variable {N H : ℕ} {C : Setup N H} {e : ℕ} {q : ℝ}

theorem Path.solves {v : ℝ → State N H} (h : C.Path e v) : ODE.Solves (C.Z e (C.β e)) (v 0) v :=
  ⟨rfl,fun t _ => (h.deriv t).hasDerivWithinAt⟩

theorem block (C : Setup N H) [Nonempty (level N H q)] (hq : 0 < q)
    (hm : ¬Missing e q) {d : ℝ} (hd : -3 < d) :
    ∃ T : ℝ, 0 < T ∧ ∀ v, C.Path e v → label (v 0) = q →
      (∫ t in (0:ℝ)..T, (C.R (v t) - 2 - d)) < 0 := by
  let _ : CompactSpace (level N H q) := isCompact_iff_compactSpace.mp (level_compact q)
  obtain ⟨ϕ,hϕ⟩ := C.flow e (C.β e) q
  have hr : Continuous (fun x : level N H q => C.R x.val) :=
    C.r_form.contDiff.continuous.comp continuous_subtype_val
  let f := obs ((hr.sub (continuous_const (y := 2))).sub (continuous_const (y := d)))
  have hneg (μ : InvariantProbabilityMeasure ϕ) : observableAverage f μ.measure < 0 := by
    have hi := μ.integrable_boundedContinuous (obs hr)
    change Integrable (fun x => C.R x.val) (μ.measure : Measure (level N H q)) at hi
    change (∫ x, C.R x.val - 2 - d ∂(μ.measure : Measure (level N H q))) < 0
    rw [integral_sub (f := fun x : level N H q => C.R x.val - 2) (hi.sub (integrable_const 2)) (integrable_const d),
      integral_sub hi (integrable_const 2),integral_const,integral_const,probReal_univ,
      one_smul,one_smul]
    linarith [C.invariant_bound hq hm ϕ hϕ μ]
  obtain ⟨T,c,hT,hc,h⟩ := uniformNegativeBlock_of_invariantAverage_neg ϕ f hneg
  refine ⟨T,hT,fun v hv hl => ?_⟩
  let x : level N H q := ⟨v 0,hv.unit 0,hl⟩
  have hx : ODE.Solves (C.Z e (C.β e)) (v 0) (fun t => (ϕ t x).val) :=
    ⟨by simp [x],fun t _ => (hϕ x t).hasDerivWithinAt⟩
  have he := hv.solves.unique hx (C.smooth _ _).locallyLipschitz
  refine lt_of_eq_of_lt ?_ ((h x).trans_lt (neg_neg_of_pos hc))
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT.le]
  intro t ht
  change C.R (v t) - 2 - d = _
  rw [he (mem_Ici.mpr ht.1)]
  rfl

end Setup

end Stability.Reward
