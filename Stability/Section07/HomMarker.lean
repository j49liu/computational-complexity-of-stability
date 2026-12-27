import Stability.Section07.HomPhase

/-! Express angular speed by the imaginary part of a logarithmic
derivative. Positivity is required only on the chosen ray. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross


variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}

def logarithmic (G : U → U) (Q : U → ℂ) (x : U) :=
  fderiv ℝ Q x (G x) / Q x

def Arc (G : U → U) (N : Set U) (γ : ℝ → U) (a c : ℝ) :=
  ∀ t ∈ Icc a c, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N

open Countdown.Midpoint

/-- True placements for one certified chain. Only these arcs need
a margin from the rim. -/
def Selected (o : CounterChart d f N G R η) (e : ℕ) (γ : ℝ → U) (c : ℝ) :=
  Arc G N γ 0 c ∧ ∃ B u l v, o.net.Trace o.width B γ c
    (graph d).start u l (graph d).start v ∧ Certified f e (l.map WireEdge.label)

structure Marker (o : CounterChart d f N G R η) where
  Q : U → ℂ
  smooth : ContDiff ℝ 1 Q
  avoids : ∀ e γ c, Selected o e γ c → ∀ t ∈ Icc 0 c, Q (γ t) ≠ 0
  ray : ∀ x ∈ N, o.hit x ↔ Ray (Q x)
  positive : ∀ x ∈ N, o.hit x → 0 < (logarithmic G Q x).im

theorem Marker.phase (m : Marker o) (hac : a ≤ c) (hg : Arc G N γ a c)
    (hs : ∀ t ∈ Icc a c, m.Q (γ t) ≠ 0) :
    ∃ θ : ℝ → ℝ,
      (∀ t ∈ Icc a c, HasDerivAt θ (logarithmic G m.Q (γ t)).im t) ∧
      ∀ t ∈ Icc a c, o.hit (γ t) ↔ ∃ j : ℤ, θ t = (j:ℝ)*(2*π) := by
  have hc : ContinuousOn γ (Icc a c) := fun t ht => (hg t ht).1.continuousAt.continuousWithinAt
  have hq : ContinuousOn (logarithmic G m.Q ∘ γ) (Icc a c) := by
    exact (((m.smooth.continuous_fderiv one_ne_zero).clm_apply o.smooth.continuous).comp_continuousOn hc).div
      (m.smooth.continuous.comp_continuousOn hc) hs
  have hy (t) (ht : t ∈ Icc a c) : HasDerivAt (m.Q ∘ γ)
      (logarithmic G m.Q (γ t) * m.Q (γ t)) t := by
    rw [logarithmic,div_mul_cancel₀ _ (hs _ ht)]
    exact ((m.smooth.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (hg t ht).1
  obtain ⟨θ,hd,hr⟩ := phase_on hac hq (y := m.Q ∘ γ) hy
    (hs a ⟨le_rfl,hac⟩)
  exact ⟨θ,hd,fun t ht => (m.ray _ (hg t ht).2).trans (hr t ht)⟩


end Stability.Homogeneous
