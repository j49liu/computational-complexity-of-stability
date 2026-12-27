import Stability.Section07.HomLaw

/-! The pointwise law supplies both angular hypotheses. This proof
does not assume the angular trajectory stays in the working chart. -/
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

namespace Law
variable (h : Law m e L F k)
include h

theorem angular : Angular m e F k (1/2) := by
  refine ⟨by norm_num,h.smooth.locallyLipschitz,h.hom,fun u hu => ?_⟩
  obtain ⟨y,B,p,hy,hu,hB⟩ := sphere_orbit h.smooth hu
  refine ⟨y,B,p,?_⟩
  by_cases hs : ∃ t, F (y t) = 0
  · obtain ⟨t,ht⟩ := hs
    have hz : tangent F (y t) = 0 := by simp [tangent,drift,ht,Radial.dot,coord]
    have he := stationary_orbit (tangent_smooth h.smooth).locallyLipschitz hy.2 hz
    exact Or.inl (two_sided (f := B) (fun s => by
      apply (hB s).congr_deriv
      simp [drift,he s,ht,Radial.dot,coord]))
  have hw (s) : last (y s) ≠ 0 := fun he => hs ⟨s,h.equator _ he⟩
  have hv (s) : L (point (y s)) ≠ 0 := by
    intro he
    apply hs
    exact ⟨s,by rw [h.field _ (hu _) (hw s),he,zero_smul]⟩
  have flow (s) : HasDerivAt (fun t => point (y t))
      (L (point (y s)) • G (point (y s))) s :=
    push_deriv (hu _) (hw s) ((hy.2 s).congr_deriv (h.components (hu _) (hw s)).2)
  refine .inr ⟨fun t => point (y t),fun t => L (point (y t)),?_,hv,
    fun s he => hv s (h.rim _ he),flow,fun t =>
      (hB t).congr_deriv (h.components (hu _) (hw t)).1,fun t => h.disk _,?_⟩
  · exact h.continuous.comp (continuous_iff_continuousAt.mpr fun s => (flow s).continuousAt)
  intro t ht
  refine ⟨(h.test _ ht).1,fun s hs => ?_⟩
  rw [hs.2.antisymm hs.1]
  exact (h.test _ ht).2

theorem both :
    CompleteAnnuli F ∧ CompleteAnnuli (fun x => last x • F x) ∧
    (ODE.LS F ↔ Set.Finite {j | Rates.Universal.U e j}) ∧
    (ODE.LS (fun x => last x • F x) ↔ Set.Finite {j | Rates.Universal.U e j}) :=
  h.angular.both h.northern h.equator

end Law

end Stability.Homogeneous

