import Stability.Section07.HomPush
import Stability.Section07.HomDecayLossRay

/-! Damping changes only the radial rate. All equations in this
structure are pointwise on the unit sphere or in the open chart. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {δ : ℝ} {G : U → U} {Q : U → ℂ} {L : U → ℝ}

structure Damped (F : E → E) (k : ℕ) (δ : ℝ) (G : U → U) (Q : U → ℂ) (L : U → ℝ) : Prop where
  smooth : ContDiff ℝ 1 F
  hom : Homogeneous (k+1) F
  positive : 0 < δ
  base : Continuous G
  mark : ContDiff ℝ 1 Q
  speed : Continuous L
  rim : ∀ z, Q z = 0 → L z = 0 ∨ G z = 0
  orientation : ∀ z, Ray (Q z) → 0 < (logarithmic G Q z).im
  equator : ∀ x, radius x = 1 → last x = 0 → tangent F x = 0 ∧ drift F x = -δ
  components : ∀ x, radius x = 1 → last x ≠ 0 →
    tangent F x = L (point x) • push x (G (point x)) ∧
    drift F x = L (point x) * (logarithmic G Q (point x)).im - δ

namespace Damped
variable (h : Damped F k δ G Q L)
include h

theorem fixed (hx : radius x = 1) (ht : tangent F x = 0) : drift F x = -δ := by
  by_cases hw : last x = 0
  · exact (h.equator _ hx hw).2
  obtain ⟨hp,hd⟩ := h.components _ hx hw
  rw [hd]
  have hv := push_deriv (y := fun _ => x) (t := 0) hx hw
    ((hasDerivAt_const (0:ℝ) x).congr_deriv (ht.symm.trans hp))
  rcases smul_eq_zero.mp (hv.unique (hasDerivAt_const _ _)) with he|he
  · rw [he,zero_mul,zero_sub]
  simp [logarithmic,he]

theorem unique : F x = 0 ↔ x = 0 := by
  constructor
  · intro he
    by_contra hx
    have hz : F (Columns.unit x) = 0 := by rw [Columns.unit,h.hom,he,smul_zero]
    have hd : drift F (Columns.unit x) = 0 := by simp [drift,hz,Radial.dot,coord]
    have ht : tangent F (Columns.unit x) = 0 := by simp [tangent,hz,hd]
    linarith [h.fixed (normalized hx) ht,h.positive]
  rintro rfl
  simpa using h.hom 0 0

theorem moving (hy : ∀ t, HasDerivAt y (tangent F (y t)) t)
    (hu : ∀ t, radius (y t) = 1) (hn : ∀ t, tangent F (y t) ≠ 0) (t : ℝ) :
    L (point (y t)) ≠ 0 ∧ Q (point (y t)) ≠ 0 ∧
    HasDerivAt (fun s => point (y s)) (L (point (y t)) • G (point (y t))) t ∧
    drift F (y t) = L (point (y t)) * (logarithmic G Q (point (y t))).im - δ := by
  have hw : last (y t) ≠ 0 := fun e => hn _ (h.equator _ (hu t) e).1
  obtain ⟨ht,hd⟩ := h.components _ (hu t) hw
  have hl : L (point (y t)) ≠ 0 := fun e => hn t (by rw [ht,e,zero_smul])
  refine ⟨hl,?_,push_deriv (hu t) hw ((hy t).congr_deriv ht),hd⟩
  intro he
  rcases h.rim _ he with hz | hz
  · exact hl hz
  have h₀ : Lift.inclusion 0 = 0 := by
    apply (sep 2).symm.injective
    rw [Lift.inclusion,LinearIsometryEquiv.symm_apply_apply,map_zero]
    funext i
    induction i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Pi.zero_apply]
  exact hn t (by rw [ht,hz]; simp [push,h₀,Radial.project,Radial.dot,coord])

end Damped

end Stability.Homogeneous
