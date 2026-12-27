import Stability.Section10.WeakTransfer
import Stability.Section10.DegreePadding

/-! # Preservation of the analytic obstruction under degree padding

The added equations leave the zero section invariant. Restricting an
analytic Lyapunov function to this section recovers one for the input
field, both for the degree adjustment and for each further linear sink. -/

noncomputable section
namespace Stability.Factor
open Plane Pad Power DegreePad

variable {n m d : ℕ}

private theorem pull_section {E K L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {F : E → E} {G : K → K}
    (u : K ≃L[ℝ] L) (i : E →L[ℝ] L) (hi : Function.Injective i)
    (he : ∀ x, u (G (u.symm (i x))) = i (F x)) : Weak G → Weak F := by
  let j := u.symm.toContinuousLinearMap.comp i
  have hin : Function.Injective j := u.symm.injective.comp hi
  refine pull_linear j hin ?_
  intro y
  apply u.injective
  change u (u.symm (i (F y))) = u (G (u.symm (i y)))
  rw [he,u.apply_symm_apply]

private theorem pull_pair {e : ℕ} (hd : 2 ≤ d) :
    Weak (Poly.field (n+2) (DegreePad.index n d e)) → Weak (Poly.field n e) := by
  let i : Space n →L[ℝ] Pair (Space n) :=
    ((ContinuousLinearMap.id ℝ (Space n)).prod 0).prod 0
  refine pull_section (splitPair n) i (fun _ _ h => congrArg (fun p => p.1.1) h) ?_
  intro x
  rw [formula, ContinuousLinearEquiv.apply_symm_apply]
  change pair d _ ((x, 0), 0) = ((Poly.field n e x, 0), 0)
  simp [pair, Pad.field, zero_pow (show d ≠ 0 by omega)]
  rfl

private theorem pull_sink {e : ℕ} :
    Weak (Poly.field (n+1) (Padding.index n e)) → Weak (Poly.field n e) := by
  let i : Space n →L[ℝ] Space n × Extra 1 := (ContinuousLinearMap.id ℝ (Space n)).prod 0
  refine pull_section (Padding.split n) i (fun _ _ h => congrArg Prod.fst h) ?_
  intro x
  rw [Poly.field, Padding.index, Poly.decode_encode, Padding.conjugate,
    ContinuousLinearEquiv.apply_symm_apply]
  change Pad.field 1 _ (x, 0) = (Poly.field n e x, 0)
  simp [Pad.field, Poly.field]

theorem padding (hm : n+2 ≤ m) (hd : 2 ≤ d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n 2 i →
      ¬ Weak (Poly.field n i) → Poly.Domain m d (g i) ∧
        Preserves (Poly.field m (g i)) (Poly.field n i) ∧ ¬ Weak (Poly.field m (g i)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    exact ⟨_, DegreePad.index_pr n d, fun i hi hw =>
      ⟨DegreePad.valid hd hi, DegreePad.preserves _ _ hd, fun h => hw (pull_pair hd h)⟩⟩
  | succ j _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨_, (Padding.index_pr j).comp hg, fun i hi hw => ?_⟩
    obtain ⟨hv, hp, hn⟩ := h i hi hw
    exact ⟨Padding.valid hd hv, (DegreePad.next j (g i)).trans hp,
      fun h => hn (pull_sink h)⟩

end Stability.Factor
