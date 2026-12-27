import Stability.Section07.HomEscapeODE
import Stability.Section01.Preservation
import Stability.Section08.HomogeneousDegree

/-! # Odd-power padding with a fixed degree

The new scalar coordinate solves y' = -y^d. An escaping trajectory
lies in the invariant slice y = 0 and keeps its original physical time.
The added monomial has the same degree as the original homogeneous field. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Pad Power Set Filter Topology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}
    {n m d i : ℕ}

theorem Escapes.conjugate {y : H} (h : Escapes G y) {e : E ≃L[ℝ] H}
    (he : ∀ x, e (F x) = G (e x)) : Escapes F (e.symm y) := by
  obtain ⟨L,hL,γ,h₀,hd,ht⟩ := h
  refine ⟨L,hL,e.symm ∘ γ,by simp [h₀],fun t h => ?_,?_⟩
  · have h₁ : F (e.symm (γ t)) = e.symm (G (γ t)) := by
      apply e.injective
      rw [he,e.apply_symm_apply,e.apply_symm_apply]
    rw [Function.comp_apply,h₁]
    exact e.symm.hasFDerivAt.comp_hasDerivAt t (hd t h)
  let C := ‖e.toContinuousLinearMap‖ + 1
  have hc : 0 < C := by unfold C; positivity
  apply tendsto_atTop_mono _ (ht.const_mul_atTop (inv_pos.mpr hc))
  intro t
  have hm : ‖γ t‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm (γ t)‖ := by
    simpa using e.toContinuousLinearMap.le_opNorm (e.symm (γ t))
  exact (inv_mul_le_iff₀ hc).mpr (hm.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))

theorem Escapes.odd {x : E} (h : Escapes F x) (hd : 0 < d) :
    Escapes (OddFlow.field d F) (x,0) := by
  obtain ⟨L,hL,γ,h₀,he,ht⟩ := h
  refine ⟨L,hL,fun t => (γ t,0),Prod.ext h₀ rfl,fun t ha => ?_,?_⟩
  · have hz : (fun j : Fin 1 => -((0 : Extra 1) j ^ d)) = 0 := by
      funext j
      simp [zero_pow hd.ne']
    exact (he t ha).prodMk ((hasDerivAt_const t (0 : Extra 1)).congr_deriv hz.symm)
  exact tendsto_atTop_mono (fun t => norm_fst_le (γ t,(0 : Extra 1))) ht

theorem odd_extension (h : Homogeneous d F) :
    Homogeneous d (OddFlow.field d F) := by
  intro c x
  refine Prod.ext (h c _) (funext fun j => ?_)
  simp [OddFlow.field,mul_pow]

theorem homogeneous_lift (h : Homogeneous d (Poly.field n i)) :
    Homogeneous d (Poly.field (n+1) (PowerPadding.index n d i)) := by
  rw [PowerPadding.realizes]
  intro c x
  apply (Padding.split n).injective
  rw [PowerPadding.conjugacy,map_smul,map_smul,PowerPadding.conjugacy]
  exact odd_extension h c _

theorem extension_domain (hd : 0 < d) (hi : Poly.Domain n d i)
    (h : Homogeneous d (Poly.field n i)) :
    Poly.Domain (n+1) d (PowerPadding.index n d i) := by
  apply Poly.homogeneous_domain hd (homogeneous_lift h)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (Poly.nonzero hi)
  refine ⟨(Padding.split n).symm (x,0),fun he => hx ?_⟩
  have hz := congrArg (Padding.split n) he
  rw [PowerPadding.realizes,PowerPadding.conjugacy,
    ContinuousLinearEquiv.apply_symm_apply,map_zero] at hz
  exact congrArg Prod.fst hz

theorem extension_escape {x : Space n} (h : Escapes (Poly.field n i) x) (hd : 0 < d) :
    Escapes (Poly.field (n+1) (PowerPadding.index n d i)) ((Padding.split n).symm (x,0)) := by
  rw [PowerPadding.realizes]
  exact (h.odd hd).conjugate (PowerPadding.conjugacy _ _)

end Stability.Homogeneous
