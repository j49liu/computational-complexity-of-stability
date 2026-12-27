import Stability.Section07.HomOrbit
import Stability.Section07.LiftStart
import Stability.Section07.HomPhase

/-! A tangent extension to the ambient space has bounded orbits in
both time directions. This constructs a single full integral curve. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}

theorem tangent_forward (ht : LocallyLipschitz T) (hz : T 0 = 0)
    (hd : ∀ u, Radial.dot u (T u) = 0) (x : E) :
    ∀ c : ℝ, 0 ≤ c → LocalFlow.Live T x c := by
  apply (LocalFlow.evolution_lip ht hz).continuation x (radius x)
  intro t h hl
  change LocalFlow.Live T x t at hl
  obtain ⟨y,hy⟩ := hl
  have he := Angle.endpoints (f := fun s => radius (y s)^2) h (fun s hs => by
    have hv := hy.solve s (by rwa [uIcc_of_le h])
    have hh := (sq_deriv (hv.hasDerivWithinAt (s := univ))).hasDerivAt (by simp)
    rwa [hd,mul_zero] at hh)
  rw [hy.start] at he
  change ‖LocalFlow.run T x t‖ ≤ _
  rw [hy.value ht]
  exact (norm_le_radius _).trans_eq ((sq_eq_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp he.symm)

theorem tangent_orbit (ht : LocallyLipschitz T) (hz : T 0 = 0)
    (hd : ∀ u, Radial.dot u (T u) = 0) (x : E) :
    ∃ y, FullOrbit T x y ∧ ∀ t, radius (y t) = radius x := by
  have live (t : ℝ) : LocalFlow.Live T x t := by
    rcases le_total 0 t with h|h
    · exact tangent_forward ht hz hd x t h
    have hr (u : E) : Radial.dot u ((-T) u) = 0 := by
      simpa [Radial.dot,coord] using congrArg Neg.neg (hd u)
    obtain ⟨z,hz⟩ := tangent_forward ht.neg (by simp [hz]) hr x (-t) (by linarith)
    refine ⟨fun s => z (-s),⟨by simpa using hz.start,fun s hs => ?_⟩⟩
    rw [uIcc_of_ge h] at hs
    have hu := hz.solve (-s) (by
      rw [uIcc_of_le (by linarith : 0 ≤ -t)]
      exact ⟨neg_nonneg.mpr hs.2,neg_le_neg hs.1⟩)
    simpa [Function.comp_def] using! hu.scomp s (hasDerivAt_id' s).neg
  have hu (t) := LocalFlow.solves_lip ht (live t)
  refine ⟨_,⟨(LocalFlow.evolution_lip ht hz).start x,hu⟩,fun t => ?_⟩
  have he := two_sided (f := fun s => radius (LocalFlow.run T x s)^2) (fun s => by
    have hh := (sq_deriv ((hu s).hasDerivWithinAt (s := univ))).hasDerivAt (by simp)
    rwa [hd,mul_zero] at hh) t
  rw [show LocalFlow.run T x 0 = x from (LocalFlow.evolution_lip ht hz).start x] at he
  exact (sq_eq_sq₀ (sqrt_nonneg _) (sqrt_nonneg _)).mp he

end Stability.Homogeneous
