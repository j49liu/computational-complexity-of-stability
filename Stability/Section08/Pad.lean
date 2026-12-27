import Stability.Section01.Padding
import Stability.Section08.HomogeneousDegree
import Stability.Section10.FactorDynamics

/-! # Padding homogeneous Lyapunov stability in every larger dimension

A new coordinate with zero velocity stays constant. It preserves
Lyapunov stability and the dilation identity for every positive degree.
The original field is recovered on the slice where the new coordinate
vanishes, which also certifies nonvanishing of the extended field. -/
noncomputable section
namespace Stability.Uniform
open Plane Pad Power

variable {n m d i : ℕ}

private theorem stationary_ls : ODE.LS (0 : Extra 1 → Extra 1) := by
  intro ε hε
  refine ⟨ε,hε,fun x hx => ?_⟩
  have hc : ODE.Solves (0 : Extra 1 → Extra 1) x (fun _ => x) :=
    ⟨rfl,fun t _ => (hasDerivAt_const t x).hasDerivWithinAt⟩
  have hl : ContDiff ℝ 1 (0 : Extra 1 → Extra 1) := contDiff_const
  refine ⟨⟨_,hc⟩,fun v hv t ht => ?_⟩
  rw [hv.unique hc hl.locallyLipschitz ht]
  exact hx

private def addZero (n i : ℕ) :=
  Poly.encode ((Poly.decode n i).map Padding.term)

private theorem addZero_pr (n : ℕ) : Primrec (addZero n) := by
  have hm : Primrec (fun l : Poly.Table n => l.map Padding.term) :=
    Primrec.list_map (g := fun _ p => Padding.term p) .id ((Padding.term_pr n).comp .snd).to₂
  exact (Poly.encode_pr _).comp (hm.comp (Poly.decode_pr _))

private theorem addZero_formula (n i : ℕ) (x : Space (n+1)) :
    Padding.split n (Poly.field (n+1) (addZero n i) x) =
      Factor.product (Poly.field n i) (0 : Extra 1 → Extra 1) (Padding.split n x) := by
  rw [Poly.field,addZero,Poly.decode_encode,Padding.split_map]
  rfl

private theorem addZero_homogeneous (h : Homogeneous d (Poly.field n i)) :
    Homogeneous d (Poly.field (n+1) (addZero n i)) := by
  intro c x
  apply (Padding.split n).injective
  rw [map_smul,addZero_formula,addZero_formula,map_smul]
  simp [Factor.product]
  exact h c _

private theorem addZero_domain (hd : 0 < d) (hi : Poly.Domain n d i)
    (h : Homogeneous d (Poly.field n i)) : Poly.Domain (n+1) d (addZero n i) := by
  apply Poly.homogeneous_domain hd (addZero_homogeneous h)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp (Poly.nonzero hi)
  refine ⟨(Padding.split n).symm (x,0),fun he => hx ?_⟩
  have hz := congrArg (Padding.split n) he
  rw [addZero_formula,ContinuousLinearEquiv.apply_symm_apply,map_zero] at hz
  exact congrArg Prod.fst hz

private theorem addZero_ls (n i : ℕ) :
    ODE.LS (Poly.field (n+1) (addZero n i)) ↔ ODE.LS (Poly.field n i) :=
  (Euler.Cube.conjugate_ls (addZero_formula n i)).trans
    (Factor.product_ls _ stationary_ls)

theorem pad (hle : n ≤ m) (hd : 0 < d) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ i, Poly.Domain n d i → Homogeneous d (Poly.field n i) →
      Poly.Domain m d (g i) ∧ Homogeneous d (Poly.field m (g i)) ∧
      (ODE.LS (Poly.field m (g i)) ↔ ODE.LS (Poly.field n i)) := by
  induction m, hle using Nat.le_induction with
  | base => exact ⟨id,.id,fun _ hi h => ⟨hi,h,Iff.rfl⟩⟩
  | succ j _ ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,(addZero_pr j).comp hg,fun i hi hh => ?_⟩
    obtain ⟨hu,hv,hw⟩ := h i hi hh
    exact ⟨addZero_domain hd hu hv,addZero_homogeneous hv,(addZero_ls j (g i)).trans hw⟩

end Stability.Uniform

