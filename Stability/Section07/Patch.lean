import Stability.Section07.Homogenize

/-! Cleared chart data in powers of the squared radius s. The
polynomial coefficients depend on the three chart coordinates and
one rational parameter. The chart time scale is positive away from
the equator, independently of the sign of the vertical coordinate. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Filter Topology Finset

structure Patch (J : ℕ) where
  A : ℕ → Fin 3 → Polynomial
  B : ℕ → Polynomial

namespace Patch

variable {J l : ℕ} (P : Patch J)

def motion (a : ℝ) (u : U) (s : ℝ) : U :=
  fun i => ∑ j ∈ range (4*J+1), s^j * readAt a u (P.A j i)

def gain (a : ℝ) (u : U) (s : ℝ) :=
  ∑ j ∈ range (4*J+1), s^j * readAt a u (P.B j)

structure Fits (l : ℕ) : Prop where
  positive : 0 < l
  column : ∀ j ≤ 4*J, VectorForm (2*l+1)
    (fun a x => inclusion fun i => homogenize (P.A j i) (2*l+1) a x)
  scalar : ∀ j ≤ 4*J, Form (2*l) (homogenize (P.B j) (2*l))

theorem fits : ∀ᶠ l : ℕ in atTop, P.Fits l := by
  have ha : ∀ᶠ d : ℕ in atTop, ∀ i : Fin (4*J+1), VectorForm d
      (fun a x => inclusion fun t => homogenize (P.A i t) d a x) :=
    eventually_all.mpr fun i => homogeneous_column _
  have hb : ∀ᶠ d : ℕ in atTop, ∀ i : Fin (4*J+1), Form d (homogenize (P.B i) d) :=
    eventually_all.mpr fun i => homogeneous _
  obtain ⟨n,hn⟩ := eventually_atTop.mp (ha.and hb)
  filter_upwards [eventually_gt_atTop n] with l hl
  exact ⟨by omega,fun j hj => (hn (2*l+1) (by omega)).1 ⟨j,by omega⟩,
    fun j hj => (hn (2*l) (by omega)).2 ⟨j,by omega⟩⟩

def lift (h : P.Fits l) : Columns l J where
  A j := if j ≤ 4*J then
      (fun a x => inclusion fun i => homogenize (P.A j i) (2*l+1) a x) else 0
  B j := if j ≤ 4*J then homogenize (P.B j) (2*l) else 0
  column j := by
    split
    · exact h.column _ ‹_›
    intro i
    simpa [coord] using Form.zero (2*l+1)
  scalar j := by
    split
    · exact h.scalar _ ‹_›
    exact Form.zero _

variable (h : P.Fits l)

theorem last (a : ℝ) (x : E) : coord ((P.lift h).ambient a x) w = 0 := by
  simp only [Columns.ambient,coord,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul]
  apply sum_eq_zero
  intro j hj
  have h0 : coord ((P.lift h).A j a (Columns.unit x)) w = 0 := by
    simp only [lift,Nat.le_of_lt_succ (mem_range.mp hj),↓reduceIte,inclusion_w]
  exact mul_eq_zero_of_right _ h0

theorem equator (a : ℝ) (x : E) (hx : coord x w = 0) :
    (P.lift h).rate a x = 0 := by
  have he : vertical (Columns.unit x) = 0 := by
    change (sep 2).symm ((radius x)⁻¹ • x) w = 0
    rw [map_smul,Pi.smul_apply]
    exact mul_eq_zero_of_right _ hx
  apply sum_eq_zero
  intro j hj
  have hl := h.positive
  simp only [lift,Nat.le_of_lt_succ (mem_range.mp hj),↓reduceIte,homogenize,he,
    zero_pow (by omega : 2*l ≠ 0),zero_mul,mul_zero]

theorem direction (a : ℝ) (x : E) (hx : vertical x ≠ 0) (i : Fin 3) :
    coord ((P.lift h).ambient a x) i.castSucc =
      (vertical x / radius x)^(2*l+1) * P.motion a (point x) (radius x^2) i := by
  simp only [Columns.ambient,coord,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,motion,mul_sum]
  apply sum_congr rfl
  intro j hj
  have he : coord ((P.lift h).A j a (Columns.unit x)) i.castSucc =
      homogenize (P.A j i) (2*l+1) a (Columns.unit x) := by
    simp only [lift,Nat.le_of_lt_succ (mem_range.mp hj),↓reduceIte,inclusion_coord]
  have hv : vertical (Columns.unit x) = vertical x / radius x := by
    simp [vertical,Columns.unit,coord,div_eq_inv_mul]
  rw [show (sep 2).symm ((P.lift h).A j a (Columns.unit x)) i.castSucc = _ from he,
    homogenize,hv,point_unit hx]
  ring

theorem gain_eq (a : ℝ) (x : E) (hx : vertical x ≠ 0) :
    (P.lift h).rate a x = (vertical x / radius x)^(2*l) * P.gain a (point x) (radius x^2) := by
  rw [Columns.rate,gain,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hv : vertical (Columns.unit x) = vertical x / radius x := by
    simp [vertical,Columns.unit,coord,div_eq_inv_mul]
  simp only [lift,Nat.le_of_lt_succ (mem_range.mp hj),↓reduceIte,homogenize,hv,point_unit hx]
  ring

end Patch
end Stability.Radial.Lift
