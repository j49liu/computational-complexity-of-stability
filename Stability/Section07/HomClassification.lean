import Stability.Section07.HomStatic
import Stability.Section07.HomDegrees

/-! Construct the two polynomial columns and specialize the paired
reductions. No assumption about solutions of the homogeneous field
is needed in this statement. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {L : U → ℝ}
open Scalar Numeric
variable {A : Family} {q : ℕ → QCode}

namespace InspectionData

theorem cleared (s : InspectionData m q) : Nonempty (Data m q) := by
  obtain ⟨P,hP⟩ := clear_static s.D s.Y s.S
  let v (e : ℕ) (z : U) := readAt (val (q e)) z (P * s.probe.normSq^2)
  have hv (e) (z) (h : m.Q z ≠ 0) :
      0 < v e z ↔ 0 < Sensor.test s.D s.Y s.S (val (q e)) z (val (q e)) := by
    unfold v
    rw [map_mul,map_pow,
      mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ((s.norm_ne e z).mpr h)),hP _ (s.pos e)]
  have hz (e) (z) (h : m.Q z = 0) : v e z = 0 := by
    have hn := not_not.mp (mt (s.norm_ne e z).mp (not_not.mpr h))
    simp [v,hn]
  refine ⟨⟨s.code,fun i => P * s.probe.G i,P * s.probe.g,v,fun e => ?_,?_,?_⟩⟩
  · refine ⟨(Inspection.regular _ _).continuous,hz e,fun z h => ?_,fun z h => ?_,
      fun γ c h t ht => (hv e _ (m.avoids _ _ _ h t ht)).mpr (s.selected _ _ _ h t ht)⟩
    · exact (hv e z (fun he => h.1.ne (by rw [he,Complex.zero_re]))).mpr (s.disk e z h)
    exact s.test_pos e z ((hv e z (fun he => h.ne' (hz e z he))).mp h)
  · intro e z
    rw [← congrFun (s.base e) z]
    funext i
    simp [Probe.field,Probe.G,v,mul_assoc]
  intro e z
  rw [map_mul,s.logarithm]
  simp [v,mul_assoc]

theorem classification (s : InspectionData m q) :
    ∃ d₀, ∀ n ≥ 2, ∀ D ≥ d₀, AnnularReduction n D ∧
      CompleteOn Scalar.SigmaTwo (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) ∧
      CompleteOn Scalar.SigmaTwo
        (fun i => Poly.Domain n D i ∧ Homogeneous D (Poly.field n i) ∧
          NonisolatedZero (Poly.field n i) ∧ CompleteAnnuli (Poly.field n i))
        (fun i => ODE.LS (Poly.field n i)) := by
  obtain ⟨u⟩ := s.cleared
  obtain ⟨d₀,hd⟩ := u.all
  refine ⟨d₀,fun n hn D hD => ?_⟩
  have h := hd n hn D hD
  exact ⟨h,h.complete,h.restricted⟩

end InspectionData

end Stability.Homogeneous

