import Stability.Section07.Regions

/-! Explicit closed margins for both compactified sensors.
The same small third coordinate works for every positive scale,
including scales tending to zero. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Sensor
variable {δ M b q d y : ℝ}

/-- A closed subset of both required open windows. -/
def Core (δ : ℝ) (x : Joint) :=
  1/4 ≤ Z₁ x ∧ |(1-Z₂ x) - Z₁ x| ≤ 2*δ/3 * Z₁ x

theorem core_closed (δ : ℝ) : IsClosed {x | Core δ x} := by
  change IsClosed ({x : Joint | 1/4 ≤ Z₁ x} ∩
    {x : Joint | |(1-Z₂ x) - Z₁ x| ≤ 2*δ/3 * Z₁ x})
  unfold Z₁ Z₂
  apply IsClosed.inter <;> apply isClosed_le <;> fun_prop

theorem Core.windows {x : Joint} (h : Core δ x) (hp : 0 < δ) (hs : δ < 1/100) :
    indexWindow x ∧ radiusWindow δ x := by
  have hp' : 0 < Z₁ x := lt_of_lt_of_le (by norm_num) h.1
  obtain ⟨hl,hu⟩ := abs_le.mp h.2
  refine ⟨⟨?_,?_⟩,hp',h.2.trans_lt (mul_lt_mul_of_pos_right (by linarith) hp')⟩ <;>
    linarith [mul_lt_mul_of_pos_right hs hp']

def threshold (δ M : ℝ) := (δ/40)^2 / ((δ/40)^2+M^2)

theorem threshold_pos (hp : 0 < δ) (M : ℝ) : 0 < threshold δ M := by
  unfold threshold
  positivity

theorem close_plane (hb : 0 < b) (hp : 0 < δ)
    (hj : y^2/(b^2+y^2) < threshold δ M) :
    M*|y| ≤ δ/40 * b := by
  unfold threshold at hj
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hj
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow]
  linarith

theorem display_margin (hb : 0 < b) (hq : 0 < q) (hp : 0 < δ) (hs : δ < 1/100)
    (hr : |b/q - 1| ≤ δ/2)
    (hd : |d-q| ≤ δ/40 * q + M*|y|)
    (hj : y^2/(b^2+y^2) < threshold δ M) :
    0 < d ∧ 1/2 ≤ b/d ∧ b/d ≤ 2 ∧ |b/d-1| ≤ 2*δ/3 := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hq,div_le_iff₀ hq] at hr
  have hsmall := mul_lt_mul_of_pos_right hs hq
  have hpos := mul_pos hp hq
  have hb' : b ≤ 2*q := by linarith [hr.2]
  have hnear := close_plane hb hp hj
  have hD : |d-q| ≤ δ/10*q := by
    apply hd.trans
    linarith [mul_le_mul_of_nonneg_left hb' hp.le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hD
  have hl : 99/100*q ≤ d := by linarith
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hl
  refine ⟨hd',(le_div_iff₀ hd').mpr (by linarith [hr.1]),
    (div_le_iff₀ hd').mpr (by linarith [hr.2]),?_⟩
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hd',div_le_iff₀ hd']
  constructor <;> linarith [hr.1,hr.2,mul_le_mul_of_nonneg_left hl hp.le]

theorem core {u : U} (hb : 0 < b) (hq : 0 < q) (hp : 0 < δ) (hs : δ < 1/100)
    (hr : |b/q - 1| ≤ δ/2) (hd : |d-q| ≤ δ/40 * q + M*|y|)
    (hj : Z₃ (pair u (Z b d y)) < threshold δ M) :
    Core δ (pair u (Z b d y)) := by
  obtain ⟨hd',hl,hu,h⟩ := display_margin hb hq hp hs hr hd hj
  change 1/4 ≤ b*d/(b^2+d^2) ∧
    |(1-d^2/(b^2+d^2))-b*d/(b^2+d^2)| ≤ 2*δ/3*(b*d/(b^2+d^2))
  constructor
  · rw [le_div_iff₀ (by positivity),one_div]
    rw [le_div_iff₀ hd'] at hl
    rw [div_le_iff₀ hd'] at hu
    nlinarith [mul_le_mul_of_nonneg_left hu hb.le,mul_le_mul_of_nonneg_right hl hd'.le]
  have he : b/d-1 = ((1-d^2/(b^2+d^2))-b*d/(b^2+d^2))/(b*d/(b^2+d^2)) := by
    field_simp
    ring
  rwa [he,abs_div,abs_of_pos (show 0 < b*d/(b^2+d^2) by positivity),
    div_le_iff₀ (by positivity)] at h

end Sensor
end Stability.Radial.Lift
