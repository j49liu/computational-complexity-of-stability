import Stability.Section10.CubicFactor
import Stability.Section10.FactorDynamics
import Stability.Section10.FactorLists
import Stability.Section10.WeakPadding

/-! # Adding the fixed obstruction to an arbitrary quadratic system

The analytic restriction uses the invariant copy of the right factor.
There is no boundedness or forward existence prerequisite for the left
factor. This also allows the construction to be used for LS. -/
noncomputable section
namespace Stability.Factor
open Plane Pad Power Scalar Rates DegreePad
variable {n m d D : ℕ}

theorem restrict_right {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {F : E → E} {G : H → H}
    (hf : F 0 = 0) : Weak (product F G) → Weak G := by
  let i : H →L[ℝ] E × H := (0 : H →L[ℝ] E).prod (ContinuousLinearMap.id ℝ H)
  refine pull_linear i (fun _ _ h => congrArg Prod.snd h) (fun x => ?_)
  exact Prod.ext hf.symm rfl

theorem attach (n : ℕ) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i, Poly.Domain n 2 i →
      Poly.Domain (n+9) 2 (f i) ∧ Preserves (Poly.field (n+9) (f i)) (Poly.field n i) ∧
        ¬ Weak (Poly.field (n+9) (f i)) := by
  obtain ⟨j,hj,hg,hb,hp,hw⟩ := Cubic.fixed_factor
  refine ⟨_,index_pr n 7 j,fun i hi => ?_⟩
  have he : ∀ x, split n 7 (Poly.field (n+9) (index n 7 j i) x) =
      product (Poly.field n i) (Poly.field 7 j) (split n 7 x) := conjugate n 7 j i
  exact ⟨domain hi hj,(Preserves.linear _ he).trans (product_preserves _ hg hb hp),
    fun h => hw (restrict_right hi.1 ((weak_linear _ he).mp h))⟩

theorem reduction (hm : n+11 ≤ m) (hd : 2 ≤ d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n 2 i →
      Poly.Domain m d (g i) ∧ Preserves (Poly.field m (g i)) (Poly.field n i) ∧
        ¬ Weak (Poly.field m (g i)) := by
  obtain ⟨f,hf,h⟩ := attach n
  obtain ⟨g,hg,t⟩ := padding (n := n+9) hm hd
  refine ⟨_,hg.comp hf,fun i hi => ?_⟩
  obtain ⟨hv,hp,hw⟩ := h i hi
  obtain ⟨hz,hu,hs⟩ := t _ hv hw
  exact ⟨hz,hu.trans hp,hs⟩

end Stability.Factor
