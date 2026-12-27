import Stability.Section08.Test

/-! # Entire solutions of the projection equations in Lemma 8.3

Integrate the input in affine coordinates while keeping the last
coordinate fixed at its initial value. A common positive multiplier
then restores the initial radius. The construction works in both
time directions and preserves the sign of the last coordinate. -/

noncomputable section
namespace Stability.Uniform
open Real MeasureTheory intervalIntegral

private theorem normalize_projection {B : ℝ} {R S : ℝ → ℝ}
    (hb : 0 < B) (hr : ∀ t, 0 < R t) (hr₀ : R 0 = B)
    (hd : ∀ t, HasDerivAt R (2 * B * S t) t) :
    ∃ a : ℝ → ℝ, a 0 = 1 ∧ ∀ t, 0 < a t ∧ a t ^ 2 * R t = B ∧
      HasDerivAt a (-(a t)^3 * S t) t := by
  refine ⟨fun t => (√(R t / B))⁻¹, by simp [hr₀, hb.ne'], fun t => ?_⟩
  have hq := div_pos (hr t) hb
  have hp := sqrt_pos.mpr hq
  refine ⟨inv_pos.mpr hp, ?_, ?_⟩
  · rw [inv_pow, sq_sqrt hq.le, inv_div, div_mul_cancel₀ _ (hr t).ne']
  · apply ((((hd t).div_const B).sqrt hq.ne').fun_inv hp.ne').congr_deriv
    field_simp

theorem projection_exists {k : ℕ} (h : Fin k → ℝ → ℝ) (hc : ∀ i, Continuous (h i))
    (u₀ : Fin k → ℝ) (w₀ : ℝ) :
    ∃ (u : ℝ → Fin k → ℝ) (w : ℝ → ℝ), u 0 = u₀ ∧ w 0 = w₀ ∧ ∀ t,
      (∑ i, u t i ^ 2) + w t ^ 2 = (∑ i, u₀ i ^ 2) + w₀ ^ 2 ∧
      (∀ i, HasDerivAt (fun s => u s i)
        (((∑ j, u₀ j ^ 2) + w₀ ^ 2) * w t * h i t - u t i * w t * (∑ j, u t j * h j t)) t) ∧
      HasDerivAt w (-(w t)^2 * (∑ j, u t j * h j t)) t := by
  by_cases hw : w₀ = 0
  · subst w₀
    refine ⟨fun _ => u₀, fun _ => 0, rfl, rfl, fun t => ⟨rfl, fun i => ?_, ?_⟩⟩
    · simpa using hasDerivAt_const t (u₀ i)
    · simpa using hasDerivAt_const t (0 : ℝ)
  let B := (∑ i, u₀ i ^ 2) + w₀ ^ 2
  have hb : 0 < B := by unfold B; positivity
  let X (t : ℝ) (i : Fin k) := u₀ i + B * w₀ * ∫ s in (0:ℝ)..t, h i s
  have hx₀ (i) : X 0 i = u₀ i := by simp [X]
  have hx (t : ℝ) (i : Fin k) :
      HasDerivAt (fun s => X s i) (B * w₀ * h i t) t :=
    ((integral_hasDerivAt_right ((hc i).intervalIntegrable 0 t)
      ((hc i).stronglyMeasurableAtFilter _ _) (hc i).continuousAt).const_mul _).const_add _
  let R (t : ℝ) := (∑ i, X t i ^ 2) + w₀ ^ 2
  let S (t : ℝ) := w₀ * ∑ i, X t i * h i t
  have hr (t) : 0 < R t := by unfold R; positivity
  have hr₀ : R 0 = B := by simp only [R, hx₀, B]
  have hd (t) : HasDerivAt R (2 * B * S t) t := by
    have hj := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hx t i).fun_pow 2)
    apply (hj.add_const (w₀^2)).congr_deriv
    unfold S
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring
  obtain ⟨a, ha₀, ha⟩ := normalize_projection hb hr hr₀ hd
  let u (t : ℝ) (i : Fin k) := a t * X t i
  let w (t : ℝ) := a t * w₀
  refine ⟨u, w, funext (fun i => by simp [u, ha₀, hx₀]), by simp [w, ha₀], fun t => ?_⟩
  obtain ⟨_, hR, da⟩ := ha t
  have hs : (∑ i, u t i * h i t) = a t * ∑ i, X t i * h i t := by
    simp only [u, mul_assoc, Finset.mul_sum]
  refine ⟨?_, fun i => ?_, ?_⟩
  · change _ = B
    simpa only [u, w, R, mul_pow, mul_add, Finset.mul_sum] using hR
  · apply (da.fun_mul (hx t i)).congr_deriv
    rw [hs]
    change _ = B * w t * h i t - u t i * w t * _
    unfold S u w
    ring
  · apply (da.mul_const w₀).congr_deriv
    rw [hs]
    unfold S w
    ring

end Stability.Uniform
