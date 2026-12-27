import Stability.Section07.ChartForward
import Stability.Section07.HomRealize

/-! Use the original chart and its original marker for attraction.
On the rim the boosted vector field itself vanishes. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Radial Radial.Lift Scalar Numeric Plane Sensor
open Filter Topology
open Period.Routing.Chart (probe_field probe_q read_promote)
variable {K : ℝ} {P : Radial.Lift.Chart} {F : Constants K} {e n J l : ℕ}
  {v : ℝ → U} {r : ℚ} {S Ψ : Test} {A : Lift.Polynomial}
  {M B : ℝ} {hr : 0 < (r:ℝ)} {hw : F.w = 2*π*(r:ℝ)}

namespace Input
variable (P)

theorem marker (a : ℝ) : P.L.Q a = P.success.Q := probe_q _ _ _ _

theorem base (a : ℝ) (z : U) : Probe.field P.L.G a z = P.G z := probe_field ..

theorem rim (z) (hz : P.success.Q z = 0) : P.G z = 0 := by
  rw [Chart.G,Period.Routing.Chart.eval_boost]
  change ‖P.success.Q z‖ ^ 4 • _ = _
  simp [hz]

theorem rate (a : ℝ) (z : U) :
    readAt a z P.L.g = (logarithmic P.G P.success.Q z).im := by
  by_cases hz : P.success.Q z = 0
  · rw [P.L.zero _ _ (by rw [marker,hz]),logarithmic,hz,div_zero,Complex.zero_im]
  have h := P.L.chain_rule a z
  rw [marker,base] at h
  rw [logarithmic,h,mul_div_cancel_right₀ _ hz,Probe.H,Probe.im]

theorem oriented (z) (h : Ray (P.success.Q z)) :
    0 < (logarithmic P.G P.success.Q z).im := by
  rw [← rate P 0]
  rw [← marker P 0] at h
  exact P.L.up _ _ h ((P.success.probe_oriented P.oriented 0).2 z h)

theorem family (F : Constants K) (A : Lift.Polynomial) :
    ∀ᶠ l : ℕ in atTop, ∀ δ : ℕ → QCode, Computable δ → (∀ e, 0 < val (δ e)) →
      ∃ g : ℕ → ℕ, Computable g ∧ ∀ e, Poly.Domain 2 (2*(l+1)+1) (g e) ∧
        Damped (Poly.field 2 (g e)) (2*(l+1)) (val (δ e)) P.G P.success.Q
          (fun z => delay l z * readAt (val (Parameter.code F.m e)) z A) := by
  apply realize_damped (V := fun e z => readAt (val (Parameter.code F.m e)) z A)
    (Parameter.code_pr F.m).to_comp (fun i => A * P.L.G i) (A * P.L.g)
    P.continuous _ (oriented P) (fun e => (Inspection.regular _ _).continuous)
    (fun _ z hz => .inr (rim P z hz))
  · intro e z
    rw [← base P (val (Parameter.code F.m e)) z]
    funext i
    simp [Probe.field]
  · intro e z
    rw [map_mul,rate]
  rw [← marker P 0]
  exact Probe.smooth _ _ _

end Input


end Stability.Homogeneous
