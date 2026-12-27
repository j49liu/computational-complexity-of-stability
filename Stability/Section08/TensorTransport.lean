import Stability.Section08.TensorTube

/-! # Transport of the energy and loss bounds to list coordinates -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

open Plane
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → E} {g : H → H}
    {u : E → ℝ} {v : H → ℝ}

theorem controlled_map (a : E ≃ₗᵢ[ℝ] H) (hf : ∀ x, a (f x) = g (a x))
    (hu : ∀ x, v (a x) = u x) (h : Balance.Controlled f u) : Balance.Controlled g v := by
  intro ε he
  obtain ⟨δ,hd,hx⟩ := h ε he
  refine ⟨δ,hd,fun p hp => ?_⟩
  obtain ⟨x,rfl⟩ := a.surjective p
  rw [a.norm_map] at hp
  obtain ⟨w,hw,hb⟩ := hx x hp
  refine ⟨a ∘ w,Moments.map_flow a.toContinuousLinearEquiv hf x w hw,fun t ht => ?_⟩
  simp only [Function.comp_apply,a.norm_map,hu]
  exact hb t ht

def energy_map (a : E ≃ₗᵢ[ℝ] H) (hf : ∀ x, a (f x) = g (a x))
    (hu : ∀ x, v (a x) = u x) (B : Balance.Energy f u) : Balance.Energy g v where
  Q := B.Q ∘ a.symm
  smooth := B.smooth.comp (a.symm.toContinuousLinearEquiv.differentiable)
  zero := by simp [B.zero]
  lower := fun y => by simpa using B.lower (a.symm y)
  loss := by
    intro y
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [← hf,hu]
    have hd : HasFDerivAt (B.Q ∘ a.symm)
        ((fderiv ℝ B.Q (a.symm (a x))).comp
          (a.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (a x) :=
      (B.smooth _).hasFDerivAt.comp _ a.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hd.fderiv,ContinuousLinearMap.comp_apply]
    change 0 ≤ fderiv ℝ B.Q (a.symm (a x)) (a.symm (a (f x))) + 2 * u x
    rw [a.symm_apply_apply,a.symm_apply_apply]
    exact B.loss x

def permute (a : ι ≃ J) : V J ≃ₗᵢ[ℝ] V ι where
  toLinearEquiv := LinearEquiv.funCongrLeft ℝ ℝ a
  norm_map' := by
    intro x
    change ‖x ∘ a‖ = ‖x‖
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm x (a i))) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    obtain ⟨i,rfl⟩ := a.surjective j
    exact norm_le_pi_norm (x ∘ a) i

open Pad Power

def layout (a : Fin (n+2) ≃ ι) : V ι ≃ₗᵢ[ℝ] Space n := (permute a).trans (sep n)

theorem lists (a : Fin (n+2) ≃ ι) {F : ℕ → V ι → V ι} {U : ℕ → V ι → ℝ}
    (hf : ∀ j, RatForm (fun e y => F e y j)) (hu : RatForm U) :
    ∃ i k : ℕ → ℕ, Primrec i ∧ Primrec k ∧ ∀ e,
      (∀ y, layout a (F e y) = Poly.field n (i e) (layout a y)) ∧
      ∀ y, Balance.loss n (k e) (layout a y) = U e y := by
  let z (_ : ℕ) (x : V (Fin (n+2))) := x ∘ a.symm
  have hz (j : ι) : RatForm (fun e x => z e x j) := RatForm.coord (a.symm j)
  choose p hp using fun j => (hf (a j)).comp (z := z) hz
  obtain ⟨q,hq⟩ := hu.comp (z := z) hz
  obtain ⟨i,hi,hi'⟩ := print_family p
  obtain ⟨k,hk,hk'⟩ := print_family (n := n) (fun _ => q)
  have ha (e : ℕ) (y : V ι) : z e (permute a y) = y := by
    funext j
    change y (a (a.symm j)) = y j
    rw [a.apply_symm_apply]
  refine ⟨i,k,hi,hk,fun e => ⟨fun y => ?_,fun y => ?_⟩⟩
  · apply (sep n).symm.injective
    change (sep n).symm (sep n (permute a (F e y))) =
      (sep n).symm (Poly.field n (i e) (sep n (permute a y)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    funext j
    have h := hp j e (permute a y)
    simp only [ha] at h
    exact h.symm.trans (hi' e _ j).symm
  have h := hq e (permute a y)
  simp only [ha] at h
  exact (hk' e (permute a y) 0).trans h

end Stability.Uniform.Tensor
