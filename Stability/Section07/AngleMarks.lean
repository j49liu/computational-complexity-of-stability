import Stability.Section04.AngleInspection
import Stability.Section07.Marks

/-! # From the common prefix to the radial mark -/
noncomputable section
namespace Stability.Angle
open Filter Topology Radial

variable {D₀ R M δ a : ℝ} {T : ℕ → ℕ}

/-- T is the validated length as a function of the checked integer.
Only strict increase is needed. The inter-mark gain M acts on squared radii. -/
def scales (e : ℕ) (hT : StrictMono T) (hD : 0 < D₀) (hR : 1000 < R)
    (hδ : 0 < δ) (hδ' : δ < 1/100) (hM : 0 < M) (hM' : M ≤ 100) : Scales where
  q n := scale D₀ R (e + T n)
  a := 1 - δ
  b := 1 + δ
  M := M
  pos n := scale_pos hD (by linarith) _
  small := by
    have h : Tendsto (fun n => e + T n + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => by omega) hT.tendsto_atTop
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (show 1 < R by linarith)).comp h)
  lower := by linarith
  upper := by positivity
  gain := hM
  decreasing := by
    intro i j hij
    have hr : 0 < R := by linarith
    exact div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by have := hT.monotone hij; omega))
  gap := by
    intro i j hij
    have hgap := scale_gap hD hR (Nat.add_lt_add_left (hT hij) e)
    have hi := scale_pos hD (show 0 < R by linarith) (e + T i)
    have hj := scale_pos hD (show 0 < R by linarith) (e + T j)
    have hm : M * (1 + δ) ≤ 200 :=
      (mul_le_mul hM' (by linarith : 1 + δ ≤ 2) (by positivity) (by norm_num)).trans (by norm_num)
    rw [← mul_assoc]
    linarith [mul_le_mul_of_nonneg_right hm hj.le,mul_lt_mul_of_pos_right hδ' hi]

/-- A lower bound for the static parameter in the denominator estimate
at the protected scale of every genuine computation. -/
theorem static_lower {e t : ℕ} (hD : 0 < D₀) (hR : 1 ≤ R)
    (ha : scale D₀ R e ≤ 1.01 * a) : 1/2 * scale D₀ R (e+t) ≤ a := by
  have hr := zero_lt_one.trans_le hR
  have hs : scale D₀ R (e+t) ≤ scale D₀ R e :=
    div_le_div_of_nonneg_left hD.le (by positivity)
      (pow_le_pow_right₀ hR (by omega))
  linarith [scale_pos hD hr e]

/-- A successful A-test and a successful B-test in one epoch provide
a mark at the intended length, even when the first input j is unknown. -/
theorem mark_of_tests {e j n : ℕ} {d₁ d₂ s : ℝ} (hT : StrictMono T)
    (hD : 0 < D₀) (hR : 1000 < R) (hδ : 0 < δ) (hδ' : δ < 1/100)
    (hM : 0 < M) (hM' : M ≤ 100)
    (ha₁ : scale D₀ R e ≤ 1.01 * a) (ha₂ : a ≤ 1.01 * scale D₀ R e)
    (hd₁ : |d₁ / scale D₀ R j - 1| < δ/40)
    (hd₂ : |d₂ / scale D₀ R (j + T n) - 1| < δ/40)
    (h₁ : 1/2 < d₁/a) (h₂ : d₁/a < 2) (hd : 0 < d₂) (hs : |s / d₂ - 1| < 3*δ/4) :
    j = e ∧ Mark (scales e hT hD hR hδ hδ' hM hM') n s := by
  have he := static_test hD hR hδ' ha₁ ha₂ hd₁ h₁ h₂
  subst j
  obtain ⟨hl,hu⟩ := abs_lt.mp (radial_test hδ hδ' hd hd₂ hs)
  have hq := scale_pos hD (show 0 < R by linarith) (e + T n)
  change e = e ∧ (1 - δ) * scale D₀ R (e + T n) ≤ s ∧ s ≤ (1 + δ) * scale D₀ R (e + T n)
  exact ⟨rfl,(le_div_iff₀ hq).mp (by linarith),(div_le_iff₀ hq).mp (by linarith)⟩

end Stability.Angle
