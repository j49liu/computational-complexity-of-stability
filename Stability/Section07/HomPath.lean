import Stability.Section07.HomGainBound
import Stability.Section08.Clock

/-! A trajectory in angular time. Away from the stationary sets
the speed has constant sign. One hit forces it to be positive. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}

structure Moving (m : Marker o) (e : ℕ) (γ : ℝ → U) (v B : ℝ → ℝ) : Prop where
  speed : Continuous v
  moving : ∀ t, v t ≠ 0
  avoids : ∀ t, m.Q (γ t) ≠ 0
  flow : ∀ t, HasDerivAt γ (v t • G (γ t)) t
  radial : ∀ t, HasDerivAt B (v t * (logarithmic G m.Q (γ t)).im) t
  disk : ∀ t, Ray (m.Q (γ t)) → 0 < v t
  test : ∀ t, 0 < v t → γ t ∈ N ∧ o.Accepted e γ t t

namespace Moving
variable (p : Moving m e γ v B)

include p
theorem positive (ha : Ray (m.Q (γ a))) (t : ℝ) : 0 < v t := by
  by_contra! ht
  obtain ⟨s,hs⟩ := intermediate_value_univ t a p.speed (show 0 ∈ Icc (v t) (v a) from
    ⟨ht,(p.disk _ ha).le⟩)
  exact p.moving s hs

open Stability.Uniform
theorem chart (hv : ∀ t, 0 < v t) :
    ∃ z : ℝ → U, (∀ t, z (clock v t) = γ t) ∧
      ∀ a c : ℝ, a ≤ c → Arc G N z (clock v a) (clock v c) ∧
      o.Accepted e z (clock v a) (clock v c) ∧
      ∀ t ∈ Icc (clock v a) (clock v c), m.Q (z t) ≠ 0 := by
  obtain ⟨z,hz⟩ := clock_curve p.speed hv p.flow
  have cont : Continuous (clock v) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv p.speed t).continuousAt
  refine ⟨z,fun t => (hz t).1,fun a c hac => ?_⟩
  have pre := intermediate_value_Icc hac cont.continuousOn
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,_,rfl⟩ := pre ht
    rw [(hz s).1]
    exact ⟨(hz s).2,(p.test _ (hv s)).1⟩
  · intro t ht
    obtain ⟨s,_,rfl⟩ := pre ht
    rw [(hz s).1]
    exact (p.test _ (hv s)).2 s ⟨le_rfl,le_rfl⟩
  intro t ht
  obtain ⟨s,_,rfl⟩ := pre ht
  rw [(hz s).1]
  exact p.avoids s

theorem finite : {a | Ray (m.Q (γ a))}.Finite := by
  by_cases h : ∃ a, Ray (m.Q (γ a))
  · obtain ⟨a,ha⟩ := h
    have hv := p.positive ha
    obtain ⟨z,hz,h⟩ := p.chart hv
    have mono := clock_mono p.speed hv
    let T := {a | Ray (m.Q (γ a))}
    apply Set.Finite.of_injOn (mapsTo_image (clock v) T) mono.injective.injOn
    apply o.finite_hits_on z
    · rintro _ ⟨a,ha,rfl⟩
      rw [hz]
      exact (m.ray _ (p.test _ (hv a)).1).mpr ha
    rintro _ ⟨a,_,rfl⟩ _ ⟨c,_,rfl⟩ hac
    exact (h a c (mono.le_iff_le.mp hac)).1
  exact Set.finite_empty.subset fun t ht => (h ⟨t,ht⟩).elim
end Moving

end Stability.Homogeneous

