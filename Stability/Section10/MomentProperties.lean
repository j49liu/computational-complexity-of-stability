import Stability.Section10.MomentClassification

/-! # The dynamical conclusions for a numbered quadratic field

The map u reads the output in moment coordinates. A return at a single
positive time suffices to put the entire forward trajectory on the graph.
No inward inequality is needed for the return or equilibrium conclusions. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

structure Lift (D : ℕ) (f : ι → Poly ι) (G : E → E) (u : E ≃L[ℝ] State ι D) : Prop where
  formula : ∀ x, u (G x) = evaluated D f (u x)
  zero : G 0 = 0
  ls : ODE.LS G ↔ ODE.LS (original f)
  las : ODE.LAS G ↔ ODE.LAS (original f)
  gas : Inward D f → (ODE.GAS G ↔ ODE.GAS (original f))
  bounded : Inward D f → ∀ M : ℝ, ∃ B : ℝ, ∀ x, ‖x‖ ≤ M →
    (∃ v, ODE.Solves G x v) ∧ ∀ v, ODE.Solves G x v → ∀ t, 0 ≤ t → ‖v t‖ ≤ B
  stationary : ∀ x, G x = 0 → u x = graph D (base (u x)) ∧ original f (base (u x)) = 0
  periodic : ∀ x v, ODE.Solves G x v → ∀ T, 0 < T → v T = x →
    ODE.Solves (original f) (base (u x)) (base ∘ u ∘ v) ∧
    base (u (v T)) = base (u x) ∧ ∀ t, 0 ≤ t → u (v t) = graph D (base (u (v t)))

theorem Lift.stationary_zero {f : ι → Poly ι} {G : E → E} {u : E ≃L[ℝ] State ι D}
    (h : Lift D f G u) (hf : ∀ z, original f z = 0 → z = 0) (x : E) (hx : G x = 0) :
    x = 0 := by
  obtain ⟨he,hz⟩ := h.stationary x hx
  apply u.injective
  rw [he,hf _ hz,graph_zero,map_zero]

theorem Lift.no_returns {f : ι → Poly ι} {G : E → E} {u : E ≃L[ℝ] State ι D}
    (h : Lift D f G u)
    (hf : ∀ z v, ODE.Solves (original f) z v → ∀ T, 0 < T → v T = z →
      ∀ t, 0 ≤ t → v t = 0) (x v) (hv : ODE.Solves G x v) (T) (ht : 0 < T) (he : v T = x) :
    ∀ t, 0 ≤ t → v t = 0 := by
  obtain ⟨hs,hr,hg⟩ := h.periodic x v hv T ht he
  intro t h₀
  have hz : base (u (v t)) = 0 := hf _ _ hs T ht hr t h₀
  apply u.injective
  rw [hg t h₀,hz,graph_zero,map_zero]

end Stability.Moments.Polynomial
