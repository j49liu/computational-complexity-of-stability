import Stability.Section07.HomReverseBounds
import Stability.Section10.FactorDynamics

/-! # Stationary coordinates in Theorem 7.3(i)

The product norm is the larger of the two component norms. On the
new stationary axis the constant component supplies the inner radius.
A continuous linear change of coordinates can change the radii but
preserves the existence of a positive inner radius. -/
noncomputable section
namespace Stability.Homogeneous
open Plane

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}

def NonisolatedZero (F : E → E) :=
  F 0 = 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ x, x ≠ 0 ∧ ‖x‖ < ε ∧ F x = 0

theorem NonisolatedZero.of_line {x : E} (hx : x ≠ 0) (he : ∀ t : ℝ, F (t • x) = 0) :
    NonisolatedZero F := by
  refine ⟨by simpa using he 0,fun ε hε => ?_⟩
  let t := (ε / 2) / ‖x‖
  have hn := norm_pos_iff.mpr hx
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t • x,smul_ne_zero ht.ne' hx,?_,he t⟩
  rw [norm_smul,Real.norm_of_nonneg ht.le,show t = (ε / 2) / ‖x‖ from rfl,div_mul_cancel₀ _ hn.ne']
  exact half_lt_self hε

theorem NonisolatedZero.conjugate (h : NonisolatedZero G) {e : E ≃L[ℝ] H}
    (he : ∀ x, e (F x) = G (e x)) : NonisolatedZero F := by
  refine ⟨e.injective (by rw [he,map_zero,h.1]),fun ε hε => ?_⟩
  obtain ⟨r,hr,hb⟩ := Metric.continuousAt_iff.mp (e.symm.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨y,hy,hyr,hg⟩ := h.2 r hr
  refine ⟨e.symm y,by simpa using e.symm.injective.ne hy,?_,e.injective ?_⟩
  · simpa using hb (x := y) (by simpa using hyr)
  rw [he,e.apply_symm_apply,hg,map_zero]

theorem CompleteAnnuli.conjugate (h : CompleteAnnuli G) {e : E ≃L[ℝ] H}
    (he : ∀ x, e (F x) = G (e x)) : CompleteAnnuli F := by
  intro x
  obtain ⟨γ,⟨h₀,hd⟩,hb⟩ := h (e x)
  refine ⟨e.symm ∘ γ,⟨by simp [h₀],fun t => ?_⟩,fun hx => ?_⟩
  · have h₁ : F (e.symm (γ t)) = e.symm (G (γ t)) := by
      apply e.injective
      rw [he,e.apply_symm_apply,e.apply_symm_apply]
    rw [Function.comp_apply,h₁]
    exact e.symm.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hne : e x ≠ 0 := by simpa using e.injective.ne hx
  obtain ⟨a,b,ha,hb'⟩ := hb hne
  let C := ‖e.toContinuousLinearMap‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨a / C,‖e.symm.toContinuousLinearMap‖ * b,div_pos ha hc,fun t => ?_⟩
  obtain ⟨hl,hu⟩ := hb' t
  constructor
  · rw [div_le_iff₀ hc,mul_comm]
    have hm : ‖γ t‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm (γ t)‖ := by
      simpa using e.toContinuousLinearMap.le_opNorm (e.symm (γ t))
    exact hl.trans (hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _)))
  exact (e.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))

theorem CompleteAnnuli.stationary (h : CompleteAnnuli F) (hz : F 0 = 0) (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    CompleteAnnuli (Factor.product F (0 : H → H)) := by
  rintro ⟨x,y⟩
  by_cases hx : x = 0
  · subst x
    have he : Factor.product F (0 : H → H) (0,y) = 0 := Prod.ext hz rfl
    refine ⟨fun _ => (0,y),⟨rfl,fun t => ?_⟩,fun hne =>
      ⟨_,_,norm_pos_iff.mpr hne,fun _ => ⟨le_rfl,le_rfl⟩⟩⟩
    rw [he]
    exact hasDerivAt_const _ _
  obtain ⟨γ,hγ,hb⟩ := h x
  obtain ⟨a,b,ha,hb'⟩ := hb hx
  refine ⟨fun t => (γ t,y),⟨Prod.ext hγ.1 rfl,fun t =>
    (hγ.2 t).prodMk (hasDerivAt_const _ _)⟩,fun _ => ⟨a,max b ‖y‖,ha,fun t => ?_⟩⟩
  rw [Prod.norm_def]
  exact ⟨(hb' t).1.trans (le_max_left _ _),max_le_max (hb' t).2 le_rfl⟩

theorem stationary_ls (F : E → E) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ODE.LS (Factor.product F (0 : H → H)) ↔ ODE.LS F := by
  have h : TwoSidedBound (0 : H → H) 1 :=
    fun x => ⟨fun _ => x,⟨rfl,fun t => hasDerivAt_const _ _⟩,fun _ => by simp⟩
  exact Factor.product_ls _ (h.ls (ContDiff.locallyLipschitz (𝕂 := ℝ) contDiff_const))

theorem stationary_nonisolated (hz : F 0 = 0) (H : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H] :
    NonisolatedZero (Factor.product F (0 : H → H)) := by
  obtain ⟨y,hy⟩ := exists_ne (0 : H)
  apply NonisolatedZero.of_line (x := (0,y)) (fun e => hy (congrArg Prod.snd e))
  intro t
  exact Prod.ext (by simp [Factor.product,hz]) rfl

end Stability.Homogeneous
