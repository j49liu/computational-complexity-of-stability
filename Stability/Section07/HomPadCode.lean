import Stability.Section07.HomPad
import Stability.Section01.Padding
import Stability.Section08.HomogeneousDegree

/-! # Padding polynomial lists by stationary coordinates

The list convention assigns index `n` to physical dimension `n + 2`.
Use the same exponent and coefficient extension as in Section 8. The
slice where all added coordinates vanish witnesses nonvanishing, so
the exact degree survives cancellation among repeated entries. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Pad Power

variable {n m d i : ℕ}

def padOne (n i : ℕ) := Poly.encode ((Poly.decode n i).map Padding.term)

theorem padOne_pr (n : ℕ) : Primrec (padOne n) := by
  have hm : Primrec (fun l : Poly.Table n => l.map Padding.term) :=
    Primrec.list_map (g := fun _ p => Padding.term p) .id ((Padding.term_pr n).comp .snd).to₂
  exact (Poly.encode_pr _).comp (hm.comp (Poly.decode_pr _))

theorem padOne_field (n i : ℕ) (x : Space (n+1)) :
    Padding.split n (Poly.field (n+1) (padOne n i) x) =
      Factor.product (Poly.field n i) (0 : Extra 1 → Extra 1) (Padding.split n x) := by
  rw [Poly.field,padOne,Poly.decode_encode,Padding.split_map]
  rfl

theorem padOne_homogeneous (h : Homogeneous d (Poly.field n i)) :
    Homogeneous d (Poly.field (n+1) (padOne n i)) := by
  intro c x
  apply (Padding.split n).injective
  rw [map_smul,padOne_field,padOne_field,map_smul]
  exact Prod.ext (h c _) (by simp [Factor.product])

theorem padOne_domain (hd : 0 < d) (hi : Poly.Domain n d i)
    (h : Homogeneous d (Poly.field n i)) : Poly.Domain (n+1) d (padOne n i) := by
  apply Poly.homogeneous_domain hd (padOne_homogeneous h)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (Poly.nonzero hi)
  refine ⟨(Padding.split n).symm (x,0),fun he => hx ?_⟩
  have hz := congrArg (Padding.split n) he
  rw [padOne_field,ContinuousLinearEquiv.apply_symm_apply,map_zero] at hz
  exact congrArg Prod.fst hz

theorem padOne_ls (n i : ℕ) :
    ODE.LS (Poly.field (n+1) (padOne n i)) ↔ ODE.LS (Poly.field n i) :=
  (Euler.Cube.conjugate_ls (padOne_field n i)).trans (stationary_ls _ _)

theorem padOne_annuli (hi : Poly.Domain n d i) (h : CompleteAnnuli (Poly.field n i)) :
    CompleteAnnuli (Poly.field (n+1) (padOne n i)) :=
  (h.stationary hi.1 (Extra 1)).conjugate (padOne_field n i)

theorem padOne_nonisolated (hi : Poly.Domain n d i) :
    NonisolatedZero (Poly.field (n+1) (padOne n i)) :=
  (stationary_nonisolated hi.1 (Extra 1)).conjugate (padOne_field n i)

/-- A single primitive recursive map works for all codes in the fixed
dimension and degree. Each strict increase creates a stationary axis,
even when the original equilibrium is isolated. -/
theorem pad (hle : n ≤ m) (hd : 0 < d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      Poly.Domain m d (g i) ∧ Homogeneous d (Poly.field m (g i)) ∧
      (ODE.LS (Poly.field m (g i)) ↔ ODE.LS (Poly.field n i)) ∧
      (CompleteAnnuli (Poly.field n i) → CompleteAnnuli (Poly.field m (g i))) ∧
      (n < m ∨ NonisolatedZero (Poly.field n i) → NonisolatedZero (Poly.field m (g i))) := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨id,.id,fun _ hi hh => ⟨hi,hh,Iff.rfl,id,fun h => h.resolve_left (lt_irrefl _)⟩⟩
  | succ j _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,(padOne_pr j).comp hg,fun i hi hh => ?_⟩
    obtain ⟨hu,hv,hw,ha,_⟩ := h i hi hh
    exact ⟨padOne_domain hd hu hv,padOne_homogeneous hv,(padOne_ls _ _).trans hw,
      fun he => padOne_annuli hu (ha he),fun _ => padOne_nonisolated hu⟩

end Stability.Homogeneous
