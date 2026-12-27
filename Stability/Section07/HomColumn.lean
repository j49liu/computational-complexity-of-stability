import Stability.Section07.HomData

/-! Evaluate the homogeneous columns at a spherical direction before
projecting. The spare powers make both columns zero on the equator. -/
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
open Scalar Numeric
variable {A : Family} {q : ℕ → QCode}

namespace Data
variable (s : Data m q) {l : ℕ} (h : s.patch.Fits l)

theorem column (a : ℝ) (x : E) :
    (s.patch.lift h).A 0 a x =
      vertical x^(2*l+1) • Lift.inclusion (Probe.field s.P a (point x)) := by
  simp only [Patch.lift, Nat.zero_le, ↓reduceIte,patch,homogenize]
  apply (sep 2).symm.injective
  rw [map_smul,Lift.inclusion,Lift.inclusion]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  funext i
  induction i using Fin.lastCases <;> simp only [Fin.snoc_last,Fin.snoc_castSucc,Pi.smul_apply,
    smul_eq_mul,mul_zero,Probe.field]

theorem scalar (a : ℝ) (x : E) :
    (s.patch.lift h).B 0 a x = vertical x^(2*l) * readAt a (point x) s.H := by
  simp [Patch.lift,patch,homogenize]

theorem equator (a : ℝ) (hx : last x = 0) : s.field h a x = 0 := by
  have hp : 2*l ≠ 0 := by have := h.positive; omega
  change vertical x = 0 at hx
  simp [field,Columns.part,Columns.stem,s.column h,s.scalar h,hx,zero_pow hp,Radial.dot,coord]

theorem unit (a : ℝ) (hx : radius x = 1) : s.field h a x =
    Radial.project x ((s.patch.lift h).A 0 a x) + (s.patch.lift h).B 0 a x • x := by
  simp [field,Columns.part,Columns.stem,Radial.project,hx]

end Data

end Stability.Homogeneous
