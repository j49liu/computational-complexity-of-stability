import Stability.Section07.HomData

/-! The chart and the radial damping use independent rational parameters.
Specialize their polynomial templates separately and concatenate the two tables. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Plane.Pad.Power Radial Radial.Lift Scalar Numeric

theorem sum_codes {d k : ℕ} {A B : Family} (ha : VectorForm d A) (hb : VectorForm k B) :
    ∃ g : QCode → QCode → ℕ, Primrec₂ g ∧ ∀ a b,
      Poly.field 2 (g a b) = fun x => A (val a) x + B (val b) x := by
  obtain ⟨l,_,rfl⟩ := ha.supported (s := fun _ => True) trivial
  obtain ⟨r,_,rfl⟩ := hb.supported (s := fun _ => True) trivial
  refine ⟨fun a b => Poly.encode (Template.specialize l a ++ Template.specialize r b),
    ((Poly.encode_pr 2).comp (Primrec.list_append.comp
      ((Template.specialize_pr l).comp .fst) ((Template.specialize_pr r).comp .snd))).to₂,?_⟩
  intro a b
  funext x
  have happ (s t : Poly.Table 2) :
      Poly.eval (s ++ t) x = Poly.eval s x + Poly.eval t x := by simp [Poly.eval]
  rw [Poly.field,Poly.decode_encode,happ,Template.evaluate,Template.evaluate]

namespace Realization
variable {P : Fin 3 → Lift.Polynomial} {H : Lift.Polynomial} {l : ℕ} {x : E}

def patch (P : Fin 3 → Lift.Polynomial) (H : Lift.Polynomial) : Patch 0 :=
  ⟨fun _ => P,fun _ => H⟩

def principal (h : (patch P H).Fits l) : Family := ((patch P H).lift h).part 0 0

theorem principal_form (h : (patch P H).Fits l) :
    VectorForm (2*(l+1)+1) (principal h) := ((patch P H).lift h).part_form 0 0

def damping (l : ℕ) : Family := fun δ x => -(δ * (radius x^2)^(l+1)) • x

theorem damping_form (l : ℕ) : VectorForm (2*(l+1)+1) (damping l) :=
  VectorForm.identity.smul (Form.square.pow (l+1)).param.neg

private theorem inc (c : ℝ) (v : U) :
    Lift.inclusion (c • v) = c • Lift.inclusion v := by
  apply (sep 2).symm.injective
  rw [map_smul,Lift.inclusion,Lift.inclusion]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Pi.smul_apply,
    smul_eq_mul,mul_zero]

variable (h : (patch P H).Fits l)
include h

private theorem column (a : ℝ) (x : E) :
    ((patch P H).lift h).A 0 a x =
      vertical x^(2*l+1) • Lift.inclusion (Probe.field P a (point x)) := by
  rw [← inc]
  simp only [Patch.lift, Nat.zero_le, ↓reduceIte,patch,homogenize]
  rfl

private theorem scalar (a : ℝ) (x : E) :
    ((patch P H).lift h).B 0 a x = vertical x^(2*l) * readAt a (point x) H := by
  simp [Patch.lift,patch,homogenize]

theorem equator (a : ℝ) (hx : last x = 0) : principal h a x = 0 := by
  have hp : 2*l ≠ 0 := by have := h.positive; omega
  change vertical x = 0 at hx
  simp [principal,Columns.part,Columns.stem,column h,scalar h,hx,zero_pow hp,Radial.dot,coord]

theorem chart {a : ℝ} {V : U → ℝ} {G : U → U} {Q : U → ℂ}
    (hmotion : ∀ z, Probe.field P a z = V z • G z)
    (hrate : ∀ z, readAt a z H = V z * (logarithmic G Q z).im)
    (hx : radius x = 1) (hw : last x ≠ 0) :
    principal h a x = (delay l (point x) * V (point x)) •
      (push x (G (point x)) + (logarithmic G Q (point x)).im • x) := by
  have he : principal h a x = Radial.project x (((patch P H).lift h).A 0 a x) +
      ((patch P H).lift h).B 0 a x • x := by
    simp [principal,Columns.part,Columns.stem,Radial.project,hx]
  change vertical x ≠ 0 at hw
  rw [he,column h,scalar h,hrate,hmotion,inc,delay_eq l hw,hx,div_one,push,smul_add,
    Columns.project_smul,Columns.project_smul,Columns.project_smul,
    smul_smul,smul_smul,smul_smul,pow_succ]
  congr 2 <;> ring

end Realization

end Stability.Homogeneous
