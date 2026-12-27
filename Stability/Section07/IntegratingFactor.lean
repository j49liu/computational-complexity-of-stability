import Stability.Section07.TestField
import Stability.Section07.ChartMotion

/-! The real and complex integrating factors along the chart.
The chart speed may vanish or change sign on the interval. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric

open Set Filter Topology MeasureTheory intervalIntegral
namespace Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : ℝ → V}

theorem endpoint (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f (g t) t)
    (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt f (g t) (Ici 0) t := by
  rcases ht.eq_or_lt with ht|ht
  · subst t
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      ((hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self) self_mem_nhdsWithin ?_
    exact ((hg 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun s hs => (hd s hs).deriv.symm)
  exact (hd _ ht).hasDerivWithinAt

theorem same (hc : ContinuousOn f (Ici 0)) (hd : ∀ t, 0 < t → HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  constant_of_has_deriv_right_zero (hc.mono Icc_subset_Ici_self)
    (fun _ hs => (endpoint (g := fun _ => 0) hc hd continuousOn_const hs.1).mono
      (Ici_subset_Ici.mpr hs.1)) t (right_mem_Icc.mpr ht)

def time {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : ℝ → V) (t : ℝ) :=
  ∫ s in (0:ℝ)..t, g (max s 0)

@[simp] theorem time_zero : time g 0 = 0 := by simp [time]

variable [CompleteSpace V]

theorem clock (hg : ContinuousOn g (Ici 0)) (t : ℝ) :
    HasDerivAt (time g) (g (max t 0)) t := by
  have h := hg.comp_continuous (continuous_id.max continuous_const)
    (fun _ => mem_Ici.mpr (le_max_right _ _))
  exact integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

theorem clock_at (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (time g) (g t) t := by simpa [max_eq_left ht] using clock hg t

theorem cont (hg : ContinuousOn g (Ici 0)) : Continuous (time g) :=
  continuous_iff_continuousAt.mpr fun t => (clock hg t).continuousAt

theorem real {y q : ℝ → ℝ} (hc : ContinuousOn y (Ici 0)) (hq : ContinuousOn q (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt y (q t * y t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = Real.exp (time q t) * y 0 := by
  have hh := same (f := fun s => Real.exp (-(time q s)) * y s)
    ((cont hq).neg.rexp.continuousOn.mul hc) (fun s hs => by
      convert (clock_at hq hs.le).neg.exp.fun_mul (hd s hs) using 1
      ring) ht
  simp only [time_zero,neg_zero,Real.exp_zero,one_mul] at hh
  rw [← hh,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

theorem complex {y q : ℝ → ℂ} (hc : ContinuousOn y (Ici 0)) (hq : ContinuousOn q (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt y (q t * y t) t) {t : ℝ} (ht : 0 ≤ t) :
    y t = Complex.exp (time q t) * y 0 := by
  have hh := same (f := fun s => Complex.exp (-(time q s)) * y s)
    ((cont hq).neg.cexp.continuousOn.mul hc) (fun s hs => by
      convert (clock_at hq hs.le).neg.cexp.fun_mul (hd s hs) using 1
      ring) ht
  simp only [time_zero,neg_zero,Complex.exp_zero,one_mul] at hh
  rw [← hh,← mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,one_mul]

end Transport
end Stability.Radial.Lift
