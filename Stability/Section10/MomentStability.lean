import Stability.Section10.ReferenceFlow
import Stability.Section10.MomentSmall
import Stability.Section10.MomentForward

/-! # The stability assertions of Theorem 10.1 -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {f : ι → Poly ι}
    (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D)
    (h₀ : original f 0 = 0) (hz : HasFDerivAt (𝕜 := ℝ) (original f) 0 0)

include hf h₀ hz in
theorem cutoff : Nonempty (Tracking.Cutoff (original f) (diagonal (D := D) (value f))) := by
  obtain ⟨b,l,hl,hg⟩ := reference_lipschitz h₀ hz
  obtain ⟨G,hs,he,hd,hv⟩ := Tracking.reference_flow hg (reference_bounded b f)
  exact cutoff_of_reference hf h₀ b G hl hs he hd hv

include hd hf h₀ hz in
theorem stability :
    (ODE.LS (evaluated D f) ↔ ODE.LS (original f)) ∧
    (ODE.LAS (evaluated D f) ↔ ODE.LAS (original f)) ∧
    (Inward D f → (ODE.GAS (evaluated D f) ↔ ODE.GAS (original f))) := by
  obtain ⟨A⟩ := cutoff hf h₀ hz
  obtain ⟨hs,ha⟩ := local_iff (by omega) hf A
  exact ⟨hs,ha,fun hi => gas_of_inward hd hf h₀ hi A⟩

end Stability.Moments.Polynomial
