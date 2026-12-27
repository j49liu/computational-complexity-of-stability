import Stability.Section10.DegreeSink
import Stability.Section10.MomentTransport

/-! # Preserving the stability tests and the two orbit promises

The direction of transport is from the simpler field G to the field F
printed by the compiler. Uniform bounds on balls pass through any
homeomorphism between finite-dimensional spaces. -/
noncomputable section
namespace Stability.DegreePad
open Plane

variable {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : E → E} {G : H → H} {J : Z → Z}

structure Preserves (F : E → E) (G : H → H) : Prop where
  ls : ODE.LS F ↔ ODE.LS G
  las : ODE.LAS F ↔ ODE.LAS G
  gas : ODE.GAS F ↔ ODE.GAS G
  bounded : Uniform G → Uniform F
  periodic : Trivial G → Trivial F

theorem Preserves.trans (a : Preserves F G) (b : Preserves G J) : Preserves F J :=
  ⟨a.ls.trans b.ls,a.las.trans b.las,a.gas.trans b.gas,
    fun h => a.bounded (b.bounded h),fun h => a.periodic (b.periodic h)⟩

theorem Preserves.sink (F : E → E) : Preserves (Pad.field 1 F) F :=
  ⟨Pad.ls _ _,Pad.las _ _,Pad.gas _ _,Uniform.pad,Trivial.pad⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ H]

theorem Preserves.homeomorph (P : E ≃ₜ H) (hp : P 0 = 0)
    (h : ∀ x v, ODE.Solves F x v → ODE.Solves G (P x) (P ∘ v))
    (k : ∀ y w, ODE.Solves G y w → ODE.Solves F (P.symm y) (P.symm ∘ w)) :
    Preserves F G := by
  have hq : P.symm 0 = 0 := by rw [← hp,P.symm_apply_apply]
  obtain ⟨a,b,c⟩ := Moments.push P hp h k
  obtain ⟨u,v,w⟩ := Moments.push P.symm hq k h
  refine ⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩,?_,?_⟩
  · intro hg M
    obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn
      P.continuous.continuousOn
    obtain ⟨R,hR⟩ := hg L
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : H) R).exists_bound_of_continuousOn
      P.symm.continuous.continuousOn
    refine ⟨B,fun x hx => ?_⟩
    obtain ⟨⟨γ,hγ⟩,hb⟩ := hR (P x) (hL _ (by simpa using hx))
    refine ⟨⟨_,by simpa using k _ _ hγ⟩,fun η hη t ht => ?_⟩
    have he : ‖P (η t)‖ ≤ R := hb _ (h _ _ hη) t ht
    simpa using hB (P (η t)) (by simpa using he)
  intro hg x γ hγ T ht hr t h₀
  apply P.injective
  rw [hp]
  exact hg _ _ (h _ _ hγ) T ht (congrArg P hr) t h₀

theorem Preserves.linear (P : E ≃L[ℝ] H) (h : ∀ x, P (F x) = G (P x)) :
    Preserves F G :=
  homeomorph P.toHomeomorph (map_zero P) (Moments.map_flow P h)
    (Moments.map_flow P.symm (Moments.Polynomial.inverse_field P h))

end Stability.DegreePad
