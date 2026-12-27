import Plane.OscMaximal

/-! # Testing Lyapunov stability on finite solution arcs

Bounded continuation supplies forward existence from the uniform
finite-arc bound. On any existing forward solution the maximal flow
also supplies a representative differentiable through time zero. -/
noncomputable section
namespace Stability.Uniform
open Plane Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {f : E → E}

theorem arc_stability (hf : LocallyLipschitz f) (hz : f 0 = 0) :
    ODE.LS f ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (v : ℝ → E) (b : ℝ), 0 ≤ b → ‖v 0‖ < δ →
        (∀ t ∈ Icc 0 b, HasDerivAt v (f (v t)) t) → ‖v b‖ < ε := by
  rw [← (LocalFlow.realizes_lip hf hz).ls]
  let Φ := LocalFlow.evolution_lip hf hz
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hd⟩ := h ε hε
    refine ⟨δ,hδ,fun v b hb hv hs => ?_⟩
    have ha : LocalFlow.Arc f (v 0) b v := ⟨rfl,by rwa [uIcc_of_le hb]⟩
    rw [← ha.value hf]
    exact (hd _ hv b hb).2
  intro h ε hε
  obtain ⟨δ,hδ,hd⟩ := h ε hε
  refine ⟨δ,hδ,fun x hx => ?_⟩
  have bound (b : ℝ) (hb : 0 ≤ b) (hl : Φ.live x b) : ‖Φ.run x b‖ < ε := by
    obtain ⟨v,hv⟩ := (show LocalFlow.Live f x b from hl)
    change ‖LocalFlow.run f x b‖ < ε
    rw [hv.value hf]
    exact hd v b hb (hv.start.symm ▸ hx) (by rw [← uIcc_of_le hb]; exact hv.solve)
  have live := Φ.continuation x ε (fun b hb hl => (bound b hb hl).le)
  exact fun b hb => ⟨live b hb,bound b hb (live b hb)⟩

theorem full_solution (hf : LocallyLipschitz f) (hz : f 0 = 0) {x : E}
    (h : ∃ γ, ODE.Solves f x γ) :
    ∃ v : ℝ → E, v 0 = x ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt v (f (v t)) t := by
  obtain ⟨γ,hγ⟩ := h
  refine ⟨LocalFlow.run f x,(LocalFlow.evolution_lip hf hz).start x,fun t ht => ?_⟩
  exact LocalFlow.solves_lip hf ((LocalFlow.realizes_lip hf hz).maximal x γ hγ t ht).1

end Stability.Uniform

