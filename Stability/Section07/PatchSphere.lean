import Stability.Section07.Patch
import Stability.Section07.PhysicalJet
import Stability.Section07.ColumnBounds
import Stability.Section07.Construction

/-! A stationary chart direction has zero gain. This condition also
holds at the equator by homogenization. A single nonvanishing chart
coefficient certifies the upper degree for the parity adjustment. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Filter Topology Finset

namespace Patch

variable {J l : ℕ} (P : Patch J)

variable {m : ℕ}

structure Sound (m : ℕ) : Prop where
  top : ∀ e, ∃ u i, readAt (val (Parameter.code m e)) u (P.A (4*J) i) ≠ 0
  fixed : ∀ e u s, 0 < s → P.motion (val (Parameter.code m e)) u s = 0 →
    P.gain (val (Parameter.code m e)) u s = 0

variable (h : P.Fits l) (hv : P.Sound m)

include hv in
theorem leading : (P.lift h).Leading (Parameter.code m) w := by
  intro e
  obtain ⟨u,i,hi⟩ := hv.top e
  refine ⟨embed u,by change vertical _ ≠ 0; simp,?_,?_⟩
  · simp [lift]
  intro he
  have hc := congrArg (fun x => coord x i.castSucc) he
  simp [lift,homogenize] at hc
  exact hi hc

include hv in
theorem stationary (e : ℕ) (x : E)
    (hh : (P.lift h).ambient (val (Parameter.code m e)) x = 0) :
    (P.lift h).rate (val (Parameter.code m e)) x = 0 := by
  by_cases hx : vertical x = 0
  · exact P.equator h _ x hx
  have hr := radius_pos (show x ≠ 0 from fun he => hx (by simp [vertical,coord,he]))
  rw [P.gain_eq h _ x hx]
  apply mul_eq_zero_of_right
  apply hv.fixed e _ _ (by positivity)
  funext i
  have hd := P.direction h (val (Parameter.code m e)) x hx i
  rw [hh,show coord 0 i.castSucc = 0 by simp [coord]] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero _ (div_ne_zero hx hr.ne'))

variable {γ : ℚ}

def sphere (hv : P.Sound m) (hd : (P.lift h).Damps γ) (p k : ℕ) (hk : 4*J ≤ k)
    (i : Option (Fin 4)) (e : ℕ) : Sphere 2 where
  d := Columns.exponent l p
  k := k
  J := J
  w := w
  i := i
  high := by unfold Columns.exponent; omega
  order := hk
  γ := γ
  damp := hd.1
  P := (P.lift h).ambient (val (Parameter.code m e))
  β := (P.lift h).rate (val (Parameter.code m e))
  last := P.last h _
  equator := P.equator h _
  fixed := P.stationary h hv e
  bounded := hd.2 _ (Columns.parameter_le m e)
  local_bound := by
    obtain ⟨M,H⟩ := (P.lift h).ambient_bound
    exact ⟨M,H _ (Columns.parameter_le m e)⟩

variable (hd : (P.lift h).Damps γ) (p k : ℕ) (hk : 4*J ≤ k)
  (i : Option (Fin 4)) (e : ℕ)
theorem physical : (P.sphere h hv hd p k hk i e).field =
    (P.lift h).field p k γ i (val (Parameter.code m e)) := by
  funext x
  exact ((P.lift h).field_eq _ _ _ _ _ x).symm

theorem chart {x : E} {u : ℝ → E}
    (hu : ODE.Solves (P.sphere h hv hd p k hk i e).field x u) (j : Fin 3)
    {t : ℝ} (ht : 0 < t) (hw : vertical (u t) ≠ 0) :
    HasDerivAt (fun s => point (u s) j)
      (radius (u t) ^ Columns.exponent l p * parity k J i (u t) *
        (vertical (u t) / radius (u t))^(2*l) *
          P.motion (val (Parameter.code m e)) (point (u t)) (radius (u t)^2) j) t :=
  (P.sphere h hv hd p k hk i e).chart hu j.castSucc ht hw (P.direction h _ _ hw j)

end Patch
end Stability.Radial.Lift
