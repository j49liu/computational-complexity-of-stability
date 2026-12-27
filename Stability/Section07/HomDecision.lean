import Stability.Section07.HomInput
import Stability.Section07.HomTotal
import Stability.Section07.HomWeight
import Stability.Section07.HomAttraction
import Stability.Section07.HomTime

/-! Opposite outcomes for one family of homogeneous vector fields.
The first inspection suffices for both implications. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport

open Radial Radial.Lift Scalar Numeric Plane Sensor
open Filter Topology
open Period.Routing.Chart (probe_field probe_q read_promote)
variable {K : ℝ} {P : Radial.Lift.Chart} {F : Constants K} {e n J l : ℕ}
  {v : ℝ → U} {r : ℚ} {S Ψ : Test} {A : Lift.Polynomial}
  {M B : ℝ} {hr : 0 < (r:ℝ)} {hw : F.w = 2*π*(r:ℝ)}

variable (h : StaticWeight (P.site F r hr hw) S A J)
  (hp : (P.site F r hr hw).R.Pass (P.site F r hr hw).D (P.site F r hr hw).Y S Ψ)
  {X : E → E} {δ : ℝ}
  (hd : Damped X (2*(l+1)) δ P.G P.success.Q
    (fun z => delay l z * readAt (val (Parameter.code F.m e)) z A))

namespace StaticWeight
include h hp hd

theorem gas (hs : P.Sound F) (he : Index.Total e) : ODE.GAS X := by
  apply hd.gas
  intro γ hm hv
  let Z := P.site F r hr hw
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hm t).continuousAt
  have ht (t) (ht : 0 ≤ t) : 0 < test Z.D Z.Y S (Z.param e) (γ t) (Z.param e) :=
    (h.positive e l _).mp (hv t ht)
  have hz : Z.L.Q (Z.param e) (γ 0) ≠ 0 := by
    rw [show Z.L.Q (Z.param e) = _ from Input.marker P (Z.param e)]
    exact P.avoids _ (hp.2.2.2.1 _ _ (ht 0 le_rfl).le)
  have hi := total_finite (hs.forward hr hw) hp he (hd.speed.comp hc) hv (γ := γ)
    (fun t => by rw [show Z.L = P.L from rfl,Input.base]; exact hm t) hz ht
  simpa only [Chart.site,Input.marker] using hi

theorem escape {T : ℝ} (hm : ∀ z ∈ P.C, radius (embed z) ≤ M) (hM : 0 < M)
    (hv : P.Visits F e 0 B v) (hδ : δ = 1/(1+T))
    (ht : B / ((M⁻¹)^(2*l) * val (Parameter.code F.m e)^(4*J)) ≤ T) :
    ∃ x, Escapes X x := by
  have he := Inspection.positive F.m e
  obtain ⟨z,_,_,hz,_⟩ := hd.escape_of_visits (by omega) hδ hv
    (by positivity) (h.selected hp hv hm l) ht
  exact ⟨_,hz⟩

end StaticWeight


end Stability.Homogeneous
