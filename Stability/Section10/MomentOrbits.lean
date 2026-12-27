import Stability.Section10.QuadraticLift

/-! # Equilibria and returning trajectories of the quadratic lift

The graph carries precisely the trajectories of the original field.
Every positive-time return of the lift takes place on this graph,
and projection preserves the return time. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} {f : ι → Poly ι}
    {Y : State ι D} {γ : ℝ → State ι D} {T : ℝ}

private theorem constant_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {u : E} : ODE.Solves F u (fun _ => u) ↔ F u = 0 := by
  refine ⟨fun h => ?_,fun h => ⟨rfl,fun t _ => ?_⟩⟩
  · have hd := h.2 0 (mem_Ici.mpr le_rfl)
    exact (hd.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      ((hasDerivWithinAt_const 0 (Ici (0 : ℝ)) u).derivWithin (uniqueDiffWithinAt_Ici _))
  · change HasDerivWithinAt (fun _ => u) (F u) (Ici 0) t
    rw [h]
    exact hasDerivWithinAt_const _ _ _

variable (hd : 2 ≤ D) (hf : ∀ i, (f i).totalDegree ≤ D)

include hd
omit [Fintype ι] in
theorem base_graph (x : ι → ℝ) : base (graph D x) = x := by
  rw [← unpack_zero_error,base_unpack (by omega)]

include hf

theorem graph_solves {x : ι → ℝ} {δ : ℝ → ι → ℝ} (h : ODE.Solves (original f) x δ) :
    ODE.Solves (evaluated D f) (graph D x) (graph D ∘ δ) := by
  have hs : ODE.Solves (diagonal (D := D) (value f)) (x,0) (fun t => (δ t,0)) := by
    refine ⟨by simp [h.1],fun t ht => ?_⟩
    change HasDerivWithinAt (fun t => (δ t,0)) (diagonal (value f) (δ t,0)) (Ici 0) t
    rw [(centered hf).graph]
    exact (h.2 t ht).prodMk (hasDerivWithinAt_const _ _ _)
  rw [evaluated_eq]
  simpa only [Function.comp_def,unpack_zero_error] using unpack_solves (by omega) hs

theorem graph_projection (h : ODE.Solves (evaluated D f) Y γ)
    (hy : Y = graph D (base Y)) :
    (∀ t, 0 ≤ t → γ t = graph D (base (γ t))) ∧
      ODE.Solves (original f) (base Y) (base ∘ γ) := by
  have h₁ : 1 ≤ D := by omega
  rw [evaluated_eq] at h
  refine ⟨fun _ ht => invariant_graph h₁ h hy ht,?_⟩
  have he : pack Y = (base Y,0) := by
    conv_lhs => rw [hy,← unpack_zero_error,pack_unpack h₁]
  have hp := pack_solves h₁ h
  rw [he] at hp
  exact (centered hf).restrict (base Y) (pack ∘ γ) hp

theorem return_projection (h : ODE.Solves (evaluated D f) Y γ)
    (ht : 0 < T) (he : γ T = Y) :
    (∀ t, 0 ≤ t → γ t = graph D (base (γ t))) ∧
    ODE.Solves (original f) (base Y) (base ∘ γ) ∧ (base ∘ γ) T = base Y := by
  obtain ⟨hg,hs⟩ := graph_projection hd hf h (returns hd h ht he)
  exact ⟨hg,hs,congrArg base he⟩

/-- Projection preserves all coincidences along the orbit, so in
particular it preserves nonconstancy and the least positive return. -/
theorem return_coincidence (h : ODE.Solves (evaluated D f) Y γ)
    (ht : 0 < T) (he : γ T = Y) {s t : ℝ} (hs : 0 ≤ s) (ht' : 0 ≤ t) :
    γ s = γ t ↔ base (γ s) = base (γ t) := by
  have hg := (return_projection hd hf h ht he).1
  exact ⟨congrArg base,fun hh =>
    (hg s hs).trans ((congrArg (graph D) hh).trans (hg t ht').symm)⟩

theorem equilibrium_iff :
    evaluated D f Y = 0 ↔ Y = graph D (base Y) ∧ original f (base Y) = 0 := by
  refine ⟨fun h => ?_,fun ⟨hy,h⟩ => ?_⟩
  · have hs := constant_iff.mpr h
    have hp := return_projection hd hf hs zero_lt_one rfl
    exact ⟨hp.1 0 le_rfl,constant_iff.mp hp.2.1⟩
  · rw [hy]
    exact constant_iff.mp (graph_solves hd hf (constant_iff.mpr h))

theorem return_iff (ht : 0 < T) :
    (∃ γ, ODE.Solves (evaluated D f) Y γ ∧ γ T = Y) ↔
      Y = graph D (base Y) ∧ ∃ δ, ODE.Solves (original f) (base Y) δ ∧ δ T = base Y := by
  constructor
  · rintro ⟨γ,h,he⟩
    have hp := return_projection hd hf h ht he
    exact ⟨returns hd h ht he,base ∘ γ,hp.2⟩
  · rintro ⟨hy,δ,h,hδ⟩
    rw [hy]
    exact ⟨graph D ∘ δ,graph_solves hd hf h,congrArg (graph D) hδ⟩

end Stability.Moments.Polynomial

