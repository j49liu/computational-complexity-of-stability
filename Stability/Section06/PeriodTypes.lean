import Stability.Section06.PeriodPlane

/-! # Signs at the coordinate and ratio cuts -/
noncomputable section
namespace Stability.Period.Routing

private theorem sign_ordinate {y : ℝ} (hy : y^2 = 1) :
    y ≠ 0 ∧ (0 < y → y = 1) ∧ (y < 0 → y = -1) := by
  have h : y^2 = (1:ℝ)^2 := by simpa using hy
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl|rfl <;> norm_num

theorem first_cut {p : Point Output} (hc : OnCurves p) (hz : p .radius₁ = 0) :
    p .ordinate₁ ≠ 0 ∧ (0 < p .ordinate₁ → p .ordinate₁ = 1) ∧
      (p .ordinate₁ < 0 → p .ordinate₁ = -1) := by
  apply sign_ordinate
  simpa [curve,hz] using hc.1

theorem second_cut {p : Point Output} (hc : OnCurves p) (hz : p .radius₂ = 0) :
    p .ordinate₂ ≠ 0 ∧ (0 < p .ordinate₂ → p .ordinate₂ = 1) ∧
      (p .ordinate₂ < 0 → p .ordinate₂ = -1) := by
  apply sign_ordinate
  simpa [curve,hz] using hc.2

theorem split_cut {p : Point Output} (hc : OnCurves p)
    (h : p .radius₁ ≠ 0 ∨ p .radius₂ ≠ 0) (hz : Factors.split p = 0) :
    p .radius₁ ≠ 0 ∧ p .radius₂ ≠ 0 ∧ p .radius₁ * p .radius₂ ≠ 0 ∧
      (0 < p .radius₁ * p .radius₂ → p .radius₂ = Real.sqrt 2 * p .radius₁) ∧
      (p .radius₁ * p .radius₂ < 0 → p .radius₂ = -(Real.sqrt 2) * p .radius₁) := by
  have he := (split_vanishes (p .radius₁) (p .radius₂) (p .angle)).mp (by
    unfold Factors.split at hz
    rw [← split_identity hc.1 hc.2,hz,zero_mul])
  have hr : p .radius₁ ≠ 0 := by
    intro h₀
    apply h.resolve_left (not_not.mpr h₀)
    exact sq_eq_zero_iff.mp (by simpa [h₀] using he)
  have hq : p .radius₂ ≠ 0 := by
    apply ne_of_apply_ne (fun x : ℝ => x^2)
    rw [he,zero_pow (by decide : 2 ≠ 0)]
    positivity
  refine ⟨hr,hq,mul_ne_zero hr hq,?_⟩
  have he' : (p .radius₂)^2 = (Real.sqrt 2 * p .radius₁)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),he]
  have hp : 0 < Real.sqrt 2 * (p .radius₁)^2 := by positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with hp'|hn'
  · refine ⟨fun _ => hp',fun hneg => ?_⟩
    rw [hp'] at hneg
    exfalso
    nlinarith
  · refine ⟨fun hpos => ?_,fun _ => by rw [neg_mul,hn']⟩
    rw [hn'] at hpos
    exfalso
    nlinarith

end Stability.Period.Routing
