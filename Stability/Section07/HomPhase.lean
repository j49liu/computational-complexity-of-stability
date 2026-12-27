import Stability.Section07.GlobalPhase
import Stability.Section06.PeriodSegmentFiniteHits

/-! The argument on a compact time interval, with no condition
excluding a hit at either endpoint. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross


open MeasureTheory intervalIntegral

theorem phase_on {q y : ℝ → ℂ} {a c : ℝ} (hac : a ≤ c)
    (hq : ContinuousOn q (Icc a c))
    (hy : ∀ t ∈ Icc a c, HasDerivAt y (q t * y t) t) (h₀ : y a ≠ 0) :
    ∃ θ : ℝ → ℝ, (∀ t ∈ Icc a c, HasDerivAt θ (q t).im t) ∧
      ∀ t ∈ Icc a c, Ray (y t) ↔ ∃ j : ℤ, θ t = (j:ℝ) * (2*π) := by
  obtain ⟨z,_,hi⟩ := starts h₀ zero_lt_one
  let f := fun t => q (min (max a t) c)
  have hc : Continuous f :=
    hq.comp_continuous (f := fun t => min (max a t) c) (by fun_prop)
      (fun t => ⟨le_min (le_max_left ..) hac,min_le_right ..⟩)
  let P (t : ℝ) := ∫ s in a..t, f s
  have hz : P a = 0 := by simp [P]
  have hd (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt P (q t) t := by
    have he : f t = q t := by simp [f,max_eq_right ht.1,min_eq_left ht.2]
    rw [← he]
    exact integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  refine ⟨fun t => z + (P t).im,fun t ht =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht)).const_add z,?_⟩
  intro t ht
  have he := Angle.endpoints (f := fun s => Complex.exp (-P s) * y s) ht.1 (fun s hs => by
    have hm := Icc_subset_Icc le_rfl ht.2 hs
    convert (hd s hm).neg.cexp.fun_mul (hy s hm) using 1
    ring)
  have hf : y t = Complex.exp (P t) * y a := by
    rw [hz,neg_zero,Complex.exp_zero,one_mul] at he
    rw [he,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]
  rw [hf]
  simpa only [mul_one] using ray_of_factor (s := P t) (u := z+(P t).im) zero_lt_one hi (by ring)


end Stability.Homogeneous

