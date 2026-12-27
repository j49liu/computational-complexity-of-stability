import Stability.Section07.RadiusVisits
import Stability.Section07.RadiusOrbit

/-! # Lemmas 7.1 and 7.2 for a common polynomial family -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Scalar Numeric Rates Filter Topology

variable {K : ℝ}

theorem ChartFamily.radius_control {d : ℕ} (D : ChartFamily 2 d K)
    (e : ℕ) {x : Space 2} {u : ℝ → Space 2} (hu : ODE.Solves (D.V e).field x u) :
    (∀ t, 0 ≤ t → radius (u t) ≤ K * radius x) ∧
    (¬ Tendsto u atTop (𝓝 0) → ∃ n, ¬ Universal.U e n ∧
      ∀ T : ℝ, ∃ t, 0 ≤ t ∧ T < t ∧
        |radius (u t)^2 / Angle.scale 1 (Parameter.base ^ D.C.m) (e + D.C.T e n) - 1| <
          D.C.δ) := by
  have hf : LocallyLipschitz (D.V e).field := by
    rw [← D.identity,← Template.program_field]
    exact (Poly.name _ _).locallyLipschitz
  exact (D.instanceAt e).geometry.lemma_7_1 hf hu

namespace Lift
open Counter.Print

/-- The same clock and constants govern both the inspections of arbitrary
solutions and the initial radii of the selected nonconvergent solutions. -/
theorem lemmas_7_1_7_2 (hK : 1 < K) (p : ℕ) :
    ∃ (C : Constants K) (c : Padding.Cost), Primrec₂ c ∧ C.T = Padding.clock c ∧
      ∃ d₀, ∀ d ≥ d₀, ∃ D : ChartFamily 2 d K, D.C = C ∧
        (∃ k, ∀ e, (D.V e).k = k) ∧ (∀ e, Gaussian.ZeroJet p (D.V e).field) ∧
        (∀ e x u, ODE.Solves (D.V e).field x u →
          (∀ t, 0 ≤ t → radius (u t) ≤ K * radius x) ∧
          (¬ Tendsto u atTop (𝓝 0) → ∃ n, ¬ Universal.U e n ∧
            ∀ T : ℝ, ∃ t, 0 ≤ t ∧ T < t ∧
              |radius (u t)^2 / Angle.scale 1 (Parameter.base ^ C.m)
                (e + Padding.clock c e n) - 1| < C.δ)) ∧
        ∀ e n, ¬ Universal.U e n →
          ∃ x u, ODE.Solves (D.V e).field x u ∧
            radius x ^ 2 = Angle.scale 1 (Parameter.base ^ C.m) (e + Padding.clock c e n) ∧
            ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, 0 ≤ t → a ≤ radius (u t) := by
  obtain ⟨C,c,hc,ht,d₀,H⟩ := lemma_7_2 hK p
  refine ⟨C,c,hc,ht,d₀,fun d hd => ?_⟩
  obtain ⟨D,hD,hk,hjet,horbit⟩ := H d hd
  refine ⟨D,hD,hk,hjet,fun e x u hu => ?_,horbit⟩
  simpa only [hD,ht] using D.radius_control e hu

end Lift
end Stability.Radial
