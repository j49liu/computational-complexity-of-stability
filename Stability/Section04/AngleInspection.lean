import Stability.Section04.AngleCodes

/-! # The two inspections on a stack cross-section

The first test identifies the machine. The second locates the squared
physical radius within the tolerance for the radial dynamics. All
estimates are relative, uniformly over lengths of common prefixes. -/
noncomputable section
namespace Stability.Angle

def scale (D R : ℝ) (l : ℕ) := D / R ^ (l + 1)

variable {R D₀ D δ η d s a u v : ℝ}

theorem scale_pos (hD : 0 < D₀) (hR : 0 < R) (l : ℕ) : 0 < scale D₀ R l := by
  unfold scale
  positivity

theorem scale_bound (hD : 0 < D₀) (hD' : D₀ ≤ 1) (hR : 1 ≤ R) (e T : ℕ) :
    scale D₀ R (e+T) ≤ 1 / R ^ (T+1) := by
  have hr := zero_lt_one.trans_le hR
  exact (div_le_div_of_nonneg_left hD.le (by positivity : 0 < R ^ (T + 1))
    (pow_le_pow_right₀ hR (by omega : T + 1 ≤ e + T + 1))).trans
    (div_le_div_of_nonneg_right hD' (by positivity))

private theorem product_error (x y : ℝ) :
    |x * y - 1| ≤ |x - 1| * |y| + |y - 1| := by
  rw [← abs_mul,show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  exact abs_add_le _ _

theorem inspection (hR : 0 < R) (hD : 0 < D₀) (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hη : η < δ/1000) (hu : |u| ≤ η) (hv : |v| ≤ η)
    (ht : |D / D₀ - 1| < δ/100) (w : List ℕ)
    (hd : d = |D * (encode R (w ++ [1]) u - encode R (w ++ [2]) v)|) :
    |d / scale D₀ R w.length - 1| < δ/40 := by
  have h₁ : 0 < D := by
    have hp : 0 < D / D₀ := by linarith [(abs_lt.mp ht).1]
    exact (div_pos_iff_of_pos_right hD).mp hp
  have h₂ : |1 - u + v - 1| < δ/500 := by
    rw [abs_lt]
    constructor <;> linarith [(abs_le.mp hu).1,(abs_le.mp hu).2,(abs_le.mp hv).1,(abs_le.mp hv).2]
  have h₃ : 0 < 1 - u + v := by linarith [(abs_lt.mp h₂).1]
  have h₄ : |1 - u + v| < 2 := by
    rw [abs_of_pos h₃]
    linarith [(abs_lt.mp h₂).2]
  have he : d / scale D₀ R w.length = D / D₀ * (1 - u + v) := by
    rw [hd,sentinel,abs_mul,abs_of_pos h₁,abs_div,abs_of_pos (pow_pos hR _),
      abs_of_neg (show u - v - 1 < 0 by linarith),scale]
    field_simp
    ring
  rw [he]
  refine (product_error _ _).trans_lt ?_
  linarith [mul_lt_mul_of_pos_right ht (abs_pos.mpr h₃.ne'),
    mul_lt_mul_of_pos_left h₄ hδ]

theorem scale_gap (hD : 0 < D₀) (hR : 1000 < R) {i j : ℕ} (h : i < j) :
    1000 * scale D₀ R j < scale D₀ R i := by
  have hr : 0 < R := by linarith
  have hp : 1000 * R ^ (i + 1) < R ^ (j + 1) := by
    calc
      _ < R * R ^ (i+1) := mul_lt_mul_of_pos_right hR (by positivity)
      _ ≤ R ^ (j+1) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ (by linarith) (by omega)
  unfold scale
  field_simp
  exact hp

/-- The approximation is within a multiplicative factor of 1.01.
A successful first inspection forces equality of the two indices. -/
theorem static_test {e j : ℕ} (hD : 0 < D₀) (hR : 1000 < R) (hδ : δ < 1/100)
    (ha₁ : scale D₀ R e ≤ 1.01 * a) (ha₂ : a ≤ 1.01 * scale D₀ R e)
    (hd : |d / scale D₀ R j - 1| < δ/40) (h₁ : 1/2 < d/a) (h₂ : d/a < 2) :
    j = e := by
  have hr : 0 < R := by linarith
  have hp := scale_pos hD hr j
  have he := scale_pos hD hr e
  have ha : 0 < a := by linarith
  have hl := (lt_div_iff₀ ha).mp h₁
  have hu := (div_lt_iff₀ ha).mp h₂
  have hd₁ := (lt_div_iff₀ hp).mp (show 1/2 < d / scale D₀ R j by linarith [(abs_lt.mp hd).1])
  have hd₂ := (div_lt_iff₀ hp).mp (show d / scale D₀ R j < 2 by linarith [(abs_lt.mp hd).2])
  rcases lt_trichotomy j e with h|h|h
  · linarith [scale_gap hD hR h]
  · exact h
  linarith [scale_gap hD hR h]

/-- A successful second test gives the claimed tolerance on the mark. -/
theorem radial_test {Q : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hd : 0 < d) (he : |d / Q - 1| < δ/40) (hs : |s / d - 1| < 3*δ/4) :
    |s / Q - 1| < δ := by
  have hb : |s/d| < 2 := by
    rw [abs_lt]
    constructor <;> linarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2]
  have ht := product_error (d/Q) (s/d)
  rw [show d / Q * (s/d) = s/Q by rw [div_mul_div_comm, mul_comm d, mul_div_mul_right _ _ hd.ne']] at ht
  linarith [mul_le_mul_of_nonneg_right he.le (abs_nonneg (s/d)),
    mul_lt_mul_of_pos_left hb hδ]

/-- The narrower protected interval has room for the measurement error. -/
theorem protected_test {Q : ℝ} (hQ : 0 < Q) (hδ : 0 < δ) (hδ' : δ < 1/100)
    (he : |d / Q - 1| < δ/40) (hs : |s / Q - 1| ≤ δ/2) :
    0 < d ∧ |s / d - 1| < 3*δ/4 := by
  have hp : 9/10 < d/Q := by linarith [(abs_lt.mp he).1]
  have hd := (div_pos_iff_of_pos_right hQ).mp (show 0 < d/Q by linarith)
  refine ⟨hd, ?_⟩
  have hh : |s / d - 1| * (d/Q) < δ/2 + δ/40 := by
    rw [← abs_of_pos (show 0 < d/Q by positivity), ← abs_mul,
      show (s / d - 1) * (d / Q) = (s / Q - 1) - (d / Q - 1) by field_simp; ring]
    exact (abs_sub _ _).trans_lt (add_lt_add_of_le_of_lt hs he)
  exact lt_of_mul_lt_mul_right (by nlinarith [mul_lt_mul_of_pos_left hp hδ] :
    |s/d - 1| * (d/Q) < 3*δ/4 * (d/Q)) (by positivity)

end Stability.Angle
