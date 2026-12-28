import Stability.AppendixD.GeneralTurns

/-! # Integrating through a physical clock

A derivative inequality in clock time can be integrated without
inverting the clock. Subtract the primitive evaluated at the current
clock angle and apply the mean value theorem in physical time.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Set intervalIntegral

variable {a b A : ℝ} {θ y g : ℝ → ℝ}

theorem increase (hab : a ≤ b) (hc : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ v : ℝ, HasDerivAt y v t ∧ 0 ≤ v) : y a ≤ y b := by
  rcases hab.eq_or_lt with rfl|hlt
  · exact le_rfl
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope y hlt hc
    (fun t ht => (hd t ht).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨v,hv,h₀⟩ := hd t ht
  rw [hv.deriv,eq_div_iff (sub_pos.mpr hlt).ne'] at he
  linarith [mul_nonneg h₀ (sub_nonneg.mpr hab)]

structure Interval (θ : ℝ → ℝ) (a b : ℝ) : Prop where
  order : a ≤ b
  cont : ContinuousOn θ (Icc a b)
  mono : MonotoneOn θ (Icc a b)
  span : θ b - θ a ≤ 2*π

theorem Interval.part (h : Interval θ a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Interval θ a t := by
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  exact ⟨ht.1,h.cont.mono hi,h.mono.mono hi,le_trans
    (sub_le_sub (h.mono ht (right_mem_Icc.mpr h.order) ht.2) le_rfl) h.span⟩

/-- The bound applies to a partial turn too. -/
theorem Interval.upper (h : Interval θ a b) (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧ v ≤ A*q) :
    y b - y a ≤ A * (θ b - θ a) := by
  have hi : A*θ a - y a ≤ A*θ b - y b := by
    apply increase (y := fun t => A*θ t-y t) h.order ((continuousOn_const.mul h.cont).sub hy)
    intro t ht
    obtain ⟨q,v,hq,hv,h⟩ := hd t ht
    exact ⟨_,(hq.const_mul A).sub hv,sub_nonneg.mpr h⟩
  linarith

def Drift (θ y : ℝ → ℝ) (a b A : ℝ) :=
  ContinuousOn y (Icc a b) ∧ ∀ t ∈ Ioo a b,
    ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧ |v| ≤ A*q

theorem Interval.drift (h : Interval θ a b) (hd : Drift θ y a b A) (hp : 0 ≤ A) :
    |y b - y a| ≤ 8*A := by
  have hA : A*(θ b - θ a) ≤ 8*A := by
    nlinarith [h.span,Real.pi_lt_four]
  rw [abs_le]
  constructor
  · have he := h.upper (A := A) hd.1.neg (by
      intro t ht
      obtain ⟨q,v,hq,hv,hl⟩ := hd.2 t ht
      exact ⟨q,-v,hq,hv.neg,(neg_le_abs v).trans hl⟩)
    simp only [Pi.neg_apply] at he
    linarith
  apply le_trans _ hA
  apply h.upper hd.1
  intro t ht
  obtain ⟨q,v,hq,hv,hl⟩ := hd.2 t ht
  exact ⟨q,v,hq,hv,(le_abs_self v).trans hl⟩

theorem Interval.freeze (h : Interval θ a b) (hg : Continuous g)
    (hy : ContinuousOn y (Icc a b)) (hp : 0 ≤ A)
    (hd : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧
      |v-g (θ t)*q| ≤ A*q) :
    |y b - y a - ∫ r in θ a..θ b, g r| ≤ 8*A := by
  let P := fun t => ∫ r in θ a..t, g r
  have hP (t) : HasDerivAt P (g t) t := integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hr : Drift θ (fun t => y t-P (θ t)) a b A := by
    refine ⟨hy.sub (hc.comp_continuousOn h.cont),fun t ht => ?_⟩
    obtain ⟨q,v,hq,hv,hl⟩ := hd t ht
    exact ⟨q,_,hq,hv.sub ((hP _).comp t hq),hl⟩
  simpa [P,sub_right_comm] using h.drift hr hp

end Stability.Isolation.ClockTime
