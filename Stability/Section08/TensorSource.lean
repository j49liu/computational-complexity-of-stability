import Stability.Section08.TensorTransport

/-! # From tensor dynamics to the two printed lists -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

open Plane Pad Power
namespace Dynamics
variable (G : Dynamics n k)

include G in
theorem source (hn : 2 ≤ n) : ∃ m, Balance.Source m := by
  have hc : 2 ≤ Fintype.card (Axis n k) := by
    rw [Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card (Axis n k) = m+2 :=
    ⟨Fintype.card (Axis n k)-2,by omega⟩
  let a := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨d,hd,hD⟩ := G.damp
  let f (e : ℕ) := G.field e (d e)
  let u (e : ℕ) := loss (n := n) (k := k) (d e)
  have hf (i : Axis n k) := G.field_form hd i
  obtain ⟨i,j,hi,hj,hs⟩ := lists a (F := f) (U := u) hf (loss_form hd)
  refine ⟨m,i,j,hi,hj,fun e => ?_⟩
  obtain ⟨H⟩ := hD e
  obtain ⟨he,hv⟩ := hs e
  have h₃ : Homogeneous 3 (Poly.field m (i e)) := by
    intro c y
    obtain ⟨x,rfl⟩ := (layout a).surjective y
    rw [← map_smul,← he,← he]
    exact (congrArg (layout a) (G.field_scale e (d e) c x)).trans (map_smul (layout a) _ _)
  have hne : ∃ y, Poly.field m (i e) y ≠ 0 := by
    obtain ⟨x,hx⟩ := H.nonzero (by omega)
    refine ⟨layout a x,?_⟩
    rw [← he]
    exact fun h => hx ((layout a).injective (h.trans (map_zero _).symm))
  have hL : LocallyLipschitz (f e) := by
    have hdiff : ContDiff ℝ ∞ (f e) := contDiff_pi.mpr fun l => (hf l).smooth e
    exact (hdiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).locallyLipschitz
  refine ⟨⟨Poly.homogeneous_domain (by decide : 0 < 3) h₃ hne,h₃,?_,?_,
    ⟨energy_map (layout a) he hv (G.energy e (d e))⟩⟩,?_,?_⟩
  · intro c y
    obtain ⟨x,rfl⟩ := (layout a).surjective y
    rw [← map_smul,hv,hv]
    exact loss_scale _ _ _
  · intro y
    obtain ⟨x,rfl⟩ := (layout a).surjective y
    rw [hv]
    exact loss_pos H.pos.le x
  · exact fun h => controlled_map (layout a) he hv (H.controlled h hL)
  · exact fun h => Damped.necessary hL
      ((Moments.coordinates (layout a).toContinuousLinearEquiv he).1.mpr h)

end Dynamics

end Stability.Uniform.Tensor

