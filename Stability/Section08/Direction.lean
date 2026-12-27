import Stability.Section08.UniformBound
import Stability.Section08.Budget
import Stability.Section08.Clock

/-! # The odd-degree construction on the unit sphere -/
noncomputable section
namespace Stability.Uniform
open Set Filter Topology
variable {k D : ℕ} {P : MvPolynomial (Fin k) ℤ}

abbrev Direction (k : ℕ) := Base k × ℝ × ℝ

namespace Direction
open Base
variable {q : ℝ → Direction k} {x : Direction k} {j : Fin k}

def mass (x : Direction k) := energy x.1 + x.2.1^2 + x.2.2^2
def speed (x : Direction k) := ‖1 - x.1.1^2/2‖^2
def rate (D : ℕ) (j : Fin k) (x : Direction k) :=
  X x.1 j * output D x.1 * x.2.1^2 * x.2.2^2

def tangent (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Direction k) : Direction k :=
  (field D P x.1, -alpha x.1 * output D x.1 * x.2.1 * x.2.2^2,
    alpha x.1 * output D x.1 * x.2.2 * x.2.1^2)

def cleared (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k) (x : Direction k) :=
  speed x • (tangent D P x + rate D j x • x)

/-- The unit sphere is invariant. We record membership at every time. -/
structure Path (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (q : ℝ → Direction k) : Prop where
  unit : ∀ t, mass (q t) = 1
  flow : ∀ t, HasDerivAt q (tangent D P (q t)) t

def growth (D : ℕ) (j : Fin k) (q : ℝ → Direction k) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, rate D j (q s)

def BoundedGrowth (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k) :=
  ∃ L : ℝ, ∀ q, Path D P q → ∀ t, 0 ≤ t → growth D j q t ≤ L

theorem energy_nonneg (v : Base k) : 0 ≤ energy v :=
  add_nonneg (add_nonneg (alpha_nonneg _) (Finset.sum_nonneg (fun _ _ => X_nonneg _ _)))
    (B_nonneg _)

theorem parts (hx : mass x = 1) :
    energy x.1 ≤ 1 ∧ x.2.1^2 ≤ 1 ∧ x.2.2^2 ≤ 1 := by
  unfold mass at hx
  have := energy_nonneg x.1
  have := sq_nonneg x.2.1
  have := sq_nonneg x.2.2
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem speed_bounds (hx : mass x = 1) :
    1/4 ≤ speed x ∧ speed x ≤ 9/4 :=
  rotate_bounds (pieces _ (parts hx).1).1

theorem speed_cont : Continuous (speed (k := k)) := by unfold speed; fun_prop

theorem rate_le (hx : mass x = 1) (D : ℕ) (j : Fin k) : rate D j x ≤ output D x.1 := by
  obtain ⟨hs,hξ,hη⟩ := parts hx
  have h := (pieces _ hs).2.2 j
  have := X_nonneg x.1 j
  have := output_nonneg D x.1
  calc
    _ ≤ 1 * output D x.1 * 1 * 1 := by unfold rate; gcongr
    _ = _ := by ring

theorem Path.base (h : Path D P q) : Orbit D P (fun t => (q t).1) :=
  fun t => (h.flow t).fst

theorem Path.rate_cont (h : Path D P q) (j : Fin k) :
    Continuous (fun t => rate D j (q t)) := by
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun t => (h.flow t).continuousAt
  have hX : Continuous (fun t => X (q t).1 j) := by unfold X; fun_prop
  exact (((hX.mul h.base.output_cont).mul (hc.snd.fst.pow 2)).mul (hc.snd.snd.pow 2))

theorem Path.growth_deriv (h : Path D P q) (j : Fin k) (t : ℝ) :
    HasDerivAt (growth D j q) (rate D j (q t)) t :=
  clock_deriv (h.rate_cont j) t

theorem Path.identity (h : Path D P q) (ha : 0 < alpha (q 0).1) (j : Fin k) (t : ℝ) :
    growth D j q t = freq (q 0).1 j / 2 * ((q t).2.2^2 - (q 0).2.2^2) := by
  let a := freq (q 0).1 j / 2
  have hd (s : ℝ) : HasDerivAt (fun s => growth D j q s - a * (q s).2.2^2) 0 s := by
    have hdη : HasDerivAt (fun t => (q t).2.2) (tangent D P (q s)).2.2 s := (h.flow s).snd.snd
    convert (h.growth_deriv j s).sub ((hdη.pow 2).const_mul a) using 1
    have hx : X (q s).1 = X (q 0).1 := h.base.X_eq s
    have he : alpha (q s).1 = alpha (q 0).1 := h.base.alpha_eq s
    simp only [tangent,rate,hx,he,a,freq]
    field_simp
    ring
  have hh := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hz : growth D j q 0 = 0 := by simp [growth]
  unfold a at hh
  linarith

end Direction
end Stability.Uniform
