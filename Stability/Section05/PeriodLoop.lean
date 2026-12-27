import Stability.Section05.PeriodPoles
import Stability.Section05.PeriodTransport

/-! # Real loop positivity, reflection symmetry and the return matrix

For the two fundamental columns, a weighted minimum argument gives
nonnegativity. Reflection of one column gives equality of the two
diagonal entries by preservation of a Wronskian. -/
noncomputable section
namespace Stability.Period
open Filter Topology Set Real

namespace Law

private theorem left_min {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : ∀ u ∈ segment, f t ≤ f u) (hd : HasDerivAt f d t) : d ≤ 0 := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  rw [slope_comm]
  exact (slope_nonpos_iff_of_le hu.2.le).mpr (h u ⟨hu.1.le,hu.2.le.trans ht'⟩)

private theorem at_min {X Y : ℝ → ℝ} {K a b t : ℝ}
    (hi : 0 ≤ X 0) (ht : t ∈ segment)
    (hm : ∀ u ∈ segment, Real.exp (-K*t)*X t ≤ Real.exp (-K*u)*X u)
    (hc : Real.exp (-K*t)*X t ≤ Real.exp (-K*t)*Y t)
    (hd : HasDerivAt X (a*X t+b*Y t) t) (hk : a+b < K) (hb : 0 ≤ b) :
    0 ≤ Real.exp (-K*t)*X t := by
  by_contra! hn
  have he := Real.exp_pos (-K*t)
  have hneg := neg_of_mul_neg_right hn he.le
  have hlt : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  have hder := (((hasDerivAt_id' t).const_mul (-K)).exp).mul hd
  have hle := left_min (f := fun u => Real.exp (-K*u)*X u) hlt ht.2 hm hder
  have hdif := mul_nonneg hb (sub_nonneg.mpr ((mul_le_mul_iff_right₀ he).mp hc))
  have hpos : 0 < -K*X t + (a*X t + b*Y t) := by
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hk) hneg]
  linarith [mul_pos he hpos]

theorem LinearSolution.nonnegative {T : ℝ → Law} {x y : ℝ → ℝ}
    (h : LinearSolution T x y) (hb : Bounded T)
    (hbc : ∀ t ∈ segment, 0 ≤ (T t).b ∧ 0 ≤ (T t).c)
    (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) (s : ℝ) (hs : s ∈ segment) :
    0 ≤ x s ∧ 0 ≤ y s := by
  obtain ⟨C,_,hh⟩ := hb
  let K := 2*C+1
  let f := fun t => Real.exp (-K*t)*x t
  let g := fun t => Real.exp (-K*t)*y t
  have hf : ContinuousOn f segment := fun t ht =>
    (ContinuousAt.mul (by fun_prop : ContinuousAt (fun u : ℝ => Real.exp (-K*u)) t)
      (h t ht).1.continuousAt).continuousWithinAt
  have hg : ContinuousOn g segment := fun t ht =>
    (ContinuousAt.mul (by fun_prop : ContinuousAt (fun u : ℝ => Real.exp (-K*u)) t)
      (h t ht).2.continuousAt).continuousWithinAt
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨s,hs⟩ (show ContinuousOn (fun u => min (f u) (g u)) segment from hf.inf hg)
  have hpos : 0 ≤ min (f t) (g t) := by
    obtain ⟨ha,hb,hc⟩ := hh t ht
    rcases le_total (f t) (g t) with h₁|h₁
    · rw [min_eq_left h₁]
      refine at_min hx ht (fun u hu => ?_) h₁ (h t ht).1
        (show (T t).a+(T t).b < K by unfold K; linarith [(abs_le.mp ha).2,
          (abs_le.mp hb).2]) (hbc t ht).1
      have hm : min (f t) (g t) ≤ min (f u) (g u) := hmin hu
      rw [min_eq_left h₁] at hm
      exact le_trans hm (min_le_left (f u) (g u))
    · rw [min_eq_right h₁]
      have hd : HasDerivAt y (-(T t).a * y t + (T t).c * x t) t := by
        convert! (h t ht).2 using 1
        unfold lin₂
        ring
      refine at_min hy ht (fun u hu => ?_) h₁ hd
        (show -(T t).a+(T t).c < K by unfold K; linarith [(abs_le.mp ha).1,
          (abs_le.mp hc).2]) (hbc t ht).2
      have hm : min (f t) (g t) ≤ min (f u) (g u) := hmin hu
      rw [min_eq_right h₁] at hm
      exact le_trans hm (min_le_right (f u) (g u))
  have hp : 0 ≤ min (f s) (g s) := hpos.trans (hmin hs)
  exact ⟨nonneg_of_mul_nonneg_right (le_min_iff.mp hp).1 (Real.exp_pos _),
    nonneg_of_mul_nonneg_right (le_min_iff.mp hp).2 (Real.exp_pos _)⟩

theorem LinearSolution.reflection {T : ℝ → Law} {x y : ℝ → ℝ}
    (h : LinearSolution T x y) (hr : ∀ t ∈ segment, (T (1-t)).a = -(T t).a ∧
      (T (1-t)).b = (T t).b ∧ (T (1-t)).c = (T t).c) :
    LinearSolution T (fun t => x (1-t)) (fun t => -y (1-t)) := by
  intro t ht
  have hu : 1-t ∈ segment := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hd := (hasDerivAt_id' t).const_sub 1
  obtain ⟨ha,hb,hc⟩ := hr t ht
  constructor
  · convert! (h _ hu).1.comp t hd using 1
    simp only [lin₁,ha,hb]
    ring
  · convert! ((h _ hu).2.comp t hd).neg using 1
    simp only [lin₂,ha,hc]
    ring
end Law


/-- Parametrize the real loop on [0,1]. -/
def baseLaw (t : ℝ) : Law :=
  let u := Real.sin (2*π*t)
  let v := Real.cos (2*π*t)
  let p := v^2+u^4
  let b := 2*π*(v^2+u^2/2)/p
  ⟨2*π*(v*u-2*u^3*v)/(4*p),b,u^2*b/4,0,0⟩

theorem denominator (t : ℝ) : 0 < Real.cos (2*π*t)^2+Real.sin (2*π*t)^4 := by
  by_cases h : Real.cos (2*π*t) = 0
  · have hs := Real.sin_sq_add_cos_sq (2*π*t)
    rw [h] at hs ⊢
    nlinarith
  positivity

theorem base_positive (t : ℝ) : 0 ≤ (baseLaw t).b ∧ 0 ≤ (baseLaw t).c := by
  have hp := denominator t
  simp only [baseLaw]
  constructor <;> positivity

theorem base_reflection (t : ℝ) :
    (baseLaw (1-t)).a = -(baseLaw t).a ∧
    (baseLaw (1-t)).b = (baseLaw t).b ∧
    (baseLaw (1-t)).c = (baseLaw t).c := by
  simp only [baseLaw,mul_sub (2*π) 1 t,mul_one,Real.sin_two_pi_sub,Real.cos_two_pi_sub]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem base_bound : Law.Bounded baseLaw := by
  have ha : Continuous (fun t => (baseLaw t).a) := by
    simp only [baseLaw]
    fun_prop (disch := intro t; exact mul_ne_zero (by norm_num) (denominator t).ne')
  have hb : Continuous (fun t => (baseLaw t).b) := by
    simp only [baseLaw]
    fun_prop (disch := intro t; exact (denominator t).ne')
  have hc : Continuous (fun t => (baseLaw t).c) := by
    simp only [baseLaw]
    fun_prop (disch := intro t; exact (denominator t).ne')
  obtain ⟨a,A⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    ha.continuousOn
  obtain ⟨b,B⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hb.continuousOn
  obtain ⟨c,C⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max 0 (max a (max b c)), le_max_left _ _, fun t ht => ?_⟩
  have h₁ := A t ht
  have h₂ := B t ht
  have h₃ := C t ht
  rw [Real.norm_eq_abs] at h₁ h₂ h₃
  exact ⟨h₁.trans (by simp [le_max_iff]),h₂.trans (by simp [le_max_iff]),
    h₃.trans (by simp [le_max_iff])⟩

/-- Fundamental columns of the real loop. -/
structure RealLoop (x y w z : ℝ → ℝ) : Prop where
  left : Law.LinearSolution baseLaw x y
  right : Law.LinearSolution baseLaw w z
  x0 : x 0 = 1
  y0 : y 0 = 0
  w0 : w 0 = 0
  z0 : z 0 = 1

namespace RealLoop
variable {x y w z : ℝ → ℝ}

theorem determinant (h : RealLoop x y w z) :
    x 1 * z 1 - w 1 * y 1 = 1 := by
  have he := h.left.wronskian h.right
  rw [h.x0,h.y0,h.w0,h.z0] at he
  linarith

theorem reflection (h : RealLoop x y w z) : x 1 = z 1 := by
  have he := h.left.wronskian (h.right.reflection (fun t _ => base_reflection t))
  simp only [sub_self,sub_zero,h.x0,h.y0,h.w0,h.z0] at he
  linarith

theorem entries (h : RealLoop x y w z)
    {U W J : Pole.M} (hu : Pole.BasedLoop (Pole.atFinite Complex.I) U)
    (hw : Pole.BasedLoop (Pole.atFinite (-Complex.I)) W)
    (hj : Pole.BasedLoop Pole.atInfinity J) (hj' : U * W * J = 1)
    (hgauge : ((x 1 + z 1 : ℝ) : ℂ) = -((U * W) * (W * U)).trace) :
    x 1 = 3 ∧ z 1 = 3 ∧ w 1*y 1 = 8 ∧ 0 < w 1 ∧ 0 < y 1 := by
  obtain ⟨hx,hz,hbc⟩ := Pole.three_poles hu hw hj hj' !![x 1,w 1;y 1,z 1]
    (by rw [Matrix.trace_fin_two_of]; exact hgauge)
    (by rw [Matrix.det_fin_two_of]; exact h.determinant) h.reflection
  have ht : w 1 * y 1 = 8 := hbc
  have hp := (h.left.nonnegative base_bound (fun t _ => base_positive t)
    (by rw [h.x0]; norm_num) (by rw [h.y0]) 1 (right_mem_Icc.mpr zero_le_one)).2
  have hy : 0 < y 1 := lt_of_le_of_ne hp (by intro he; rw [← he,mul_zero] at ht; norm_num at ht)
  exact ⟨hx,hz,ht,pos_of_mul_pos_left (by linarith : 0 < w 1*y 1) hy.le,hy⟩

end RealLoop
end Stability.Period
