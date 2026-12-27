import Stability.Section07.HomAngular

/-! Each trajectory has bounded logarithmic gain in both time
directions. Finiteness of the input set gives a common bound. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}

open Stability.Uniform
namespace Moving
variable (p : Moving m e γ v B)
include p

theorem bounded : ∃ C : ℝ, ∀ a c, |B c - B a| ≤ C := by
  obtain ⟨z,hz⟩ := p.phase
  have hf : {t | ∃ k : ℤ, B t + z = (k:ℝ)*(2*π)}.Finite :=
    p.finite.subset fun t ht => (hz t).mpr ht
  have hc : Continuous B := continuous_iff_continuousAt.mpr fun t => (p.radial t).continuousAt
  simpa only [add_sub_add_right_eq_sub] using individual (θ := fun t => B t + z)
    hf (hc.add continuous_const)

theorem gain (hv : ∀ t, 0 < v t) (hac : a ≤ c) : m.Gain e (B c - B a) := by
  obtain ⟨z,hz,h⟩ := p.chart hv
  have hm := (clock_mono p.speed hv).monotone
  obtain ⟨hg,hx,hs⟩ := h a c hac
  obtain ⟨θ,hθ,_⟩ := m.phase (hm hac) hg hs
  refine ⟨z,_,_,θ,hm hac,hg,hx,hs,hθ,?_⟩
  have he := Angle.endpoints (f := fun t => B t - θ (clock v t)) hac (fun t ht => by
    have hd := (hθ (clock v t) ⟨hm ht.1,hm ht.2⟩).scomp t (clock_deriv p.speed t)
    rw [hz,smul_eq_mul] at hd
    simpa only [sub_self, Function.comp_apply] using (p.radial t).fun_sub hd)
  linarith

theorem uniform {C : ℝ} (hC : ∀ u, m.Gain e u → |u| ≤ C) (a c : ℝ) :
    |B c - B a| ≤ max C (2*π) := by
  have bound {a c : ℝ} (hac : a ≤ c) : |B c - B a| ≤ max C (2*π) := by
    by_cases h : ∃ t, Ray (m.Q (γ t))
    · obtain ⟨t,ht⟩ := h
      exact (hC _ (p.gain (p.positive ht) hac)).trans (le_max_left ..)
    obtain ⟨z,hz⟩ := p.phase
    have hc : Continuous B := continuous_iff_continuousAt.mpr fun t => (p.radial t).continuousAt
    have hd := phase_bound (M := 0) (θ := fun t => B t + z) hac
      (hc.add continuous_const).continuousOn (by positivity : 0 < 2*π)
      (fun t _ hh => h ⟨t 0,(hz _).mpr (hh 0).2⟩)
    apply le_trans _ (le_max_right ..)
    simpa using hd
  rcases le_total a c with h|h
  · exact bound h
  rw [abs_sub_comm]
  exact bound h
end Moving

end Stability.Homogeneous
