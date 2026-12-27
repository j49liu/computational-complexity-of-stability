import Stability.Section07.HomLS
import Stability.Section07.HomPush

/-! The spherical equation, disk positivity and static inspection are
pointwise conditions. The selected lifts use the same speed function. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {L : U → ℝ}


structure Speed (m : Marker o) (e : ℕ) (L : U → ℝ) : Prop where
  continuous : Continuous L
  rim : ∀ z, m.Q z = 0 → L z = 0
  disk : ∀ z, Ray (m.Q z) → 0 < L z
  test : ∀ z, 0 < L z → z ∈ N ∧ ∀ x ∈ square η, z = (o.net.site o.inspect).embed x →
    1/2 < o.readout z/o.a e ∧ o.readout z/o.a e < 2
  positive : ∀ γ c, Selected o e γ c → ∀ t ∈ Icc 0 c, 0 < L (γ t)

structure Law (m : Marker o) (e : ℕ) (L : U → ℝ) (F : E → E) (k : ℕ)  : Prop extends Speed m e L where
  smooth : ContDiff ℝ 1 F
  hom : Homogeneous (k+1) F
  equator : ∀ x, last x = 0 → F x = 0
  field : ∀ x, radius x = 1 → last x ≠ 0 →
    F x = L (point x) • (push x (G (point x)) + (logarithmic G m.Q (point x)).im • x)

namespace Law
variable (h : Law m e L F k)
include h

theorem northern : Northern m e F last (1/2) north L where
  smooth := north_diff
  speed := h.continuous
  lower z := unit_lower (north_unit z)
  upper z := (norm_le_radius _).trans_eq (north_unit z)
  north z := by rw [last_north]; exact inv_pos.mpr (section_pos z)
  positive := h.positive
  field z _ := by
    rw [h.field _ (north_unit z) (by rw [last_north]; exact (inv_pos.mpr (section_pos z)).ne'),
      north_push,point_north]

theorem components (hx : radius x = 1) (hw : last x ≠ 0) :
    drift F x = L (point x) * (logarithmic G m.Q (point x)).im ∧
    tangent F x = L (point x) • push x (G (point x)) := by
  have hin (u : E) (c : ℝ) :
      Radial.dot x (u + c • x) = Radial.dot x u + c * radius x^2 := by
    rw [radius_sq]
    simp only [Radial.dot,coord,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd : drift F x = L (point x) * (logarithmic G m.Q (point x)).im := by
    rw [drift,h.field x hx hw]
    have hm (s : ℝ) (u : E) : Radial.dot x (s • u) = s * Radial.dot x u := by
      simpa using dot_mul 1 s x u
    rw [hm,hin,push,project_tangent,hx,one_pow,mul_one,zero_add]
  refine ⟨hd,?_⟩
  rw [tangent,hd,hx,one_pow,one_smul,h.field x hx hw,smul_add,smul_smul,add_sub_cancel_right]
end Law

end Stability.Homogeneous

