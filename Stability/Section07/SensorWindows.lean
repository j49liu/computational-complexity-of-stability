import Stability.Section07.Exterior

/-! The two inspection windows in compactified sensor coordinates.
The strict inequalities define open sets, including at the limiting
ratios zero and infinity where the appropriate test must fail. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology
namespace Sensor

abbrev Joint := Index → ℝ
def site (x : Joint) : U := fun i => x (Sum.inl i)
def Z₁ (x : Joint) := x (Sum.inr 0)
def Z₂ (x : Joint) := x (Sum.inr 1)
def Z₃ (x : Joint) := x (Sum.inr 2)

def indexWindow (x : Joint) :=
  1/2 * (1-Z₂ x) < Z₁ x ∧ Z₁ x < 2 * (1-Z₂ x)
def radiusWindow (δ : ℝ) (x : Joint) :=
  0 < Z₁ x ∧ |(1-Z₂ x) - Z₁ x| < 3*δ/4 * Z₁ x

theorem index_open : IsOpen {x | indexWindow x} := by
  change IsOpen ({x : Joint | 1/2 * (1-Z₂ x) < Z₁ x} ∩ {x | Z₁ x < 2 * (1-Z₂ x)})
  unfold Z₁ Z₂
  apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

theorem radius_open (δ : ℝ) : IsOpen {x | radiusWindow δ x} := by
  change IsOpen ({x : Joint | 0 < Z₁ x} ∩ {x | |(1-Z₂ x) - Z₁ x| < 3*δ/4 * Z₁ x})
  unfold Z₁ Z₂
  apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop

theorem site_cont : Continuous site :=
  continuous_pi fun _ => continuous_apply _

theorem index_iff (u : U) {b : ℝ} (hb : 0 < b) (d y : ℝ) :
    indexWindow (pair u (Z b d y)) ↔ 1/2 < d/b ∧ d/b < 2 := by
  simp [indexWindow,Z₁,Z₂,pair,Z]
  constructor
  · rintro ⟨h₁,h₂⟩
    field_simp at h₁ h₂ ⊢
    constructor <;> apply lt_of_mul_lt_mul_right _ hb.le <;> linarith
  rintro ⟨h₁,h₂⟩
  field_simp at h₁ h₂ ⊢
  constructor <;> linarith [mul_lt_mul_of_pos_right h₁ hb,mul_lt_mul_of_pos_right h₂ hb]

theorem radius_iff (u : U) {b : ℝ} (hb : 0 < b) (d y δ : ℝ) :
    radiusWindow δ (pair u (Z b d y)) ↔ 0 < d ∧ |b/d - 1| < 3*δ/4 := by
  have hh : 0 < b*d/(b^2+d^2) ↔ 0 < d :=
    (div_pos_iff_of_pos_right (by positivity)).trans (mul_pos_iff_of_pos_left hb)
  simp only [radiusWindow,Z₁,Z₂,pair,Sum.elim_inr,Z,Matrix.cons_val_zero,
    Matrix.cons_val_one,hh]
  apply and_congr_right
  intro hd
  have h : b/d - 1 = (1 - d^2/(b^2+d^2) - b*d/(b^2+d^2)) / (b*d/(b^2+d^2)) := by
    field_simp
    ring
  rw [h,abs_div,abs_of_pos (show 0 < b*d/(b^2+d^2) by positivity),
    div_lt_iff₀ (show 0 < b*d/(b^2+d^2) by positivity)]

theorem cube {s : ℝ} (hs : 0 < s) (d y : ℝ) : Z s d y ∈ Icc (fun _ => -1) (fun _ => 1) := by
  have h : 0 < s^2 + d^2 := by positivity
  have h' : 0 < s^2 + y^2 := by positivity
  constructor <;> intro i <;> fin_cases i <;> simp [Z] <;>
    first | rw [div_le_iff₀ (by positivity)] | rw [le_div_iff₀ (by positivity)]
  all_goals nlinarith [sq_nonneg (s-d),sq_nonneg (s+d),sq_nonneg d,sq_nonneg y]

end Sensor
end Stability.Radial.Lift
