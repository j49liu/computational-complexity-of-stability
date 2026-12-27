import Stability.Section06.PeriodSegmentMotion

/-! Each letter has a running interval with positive clock derivative
and two constant collars. The normalized word stays at the initial and
final sections throughout the first and last quarters of the tube. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Tube.Motion
open Filter Topology Set Real
open scoped ContDiff

theorem transition_positive {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 < deriv smoothTransition t := by
  let g := expNegInvGlue
  have hg (u : ℝ) : HasDerivAt g (u⁻¹ ^ 2 * g u) u := by
    simpa [g] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 u
  have hf := (hg (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)
  have hd := (hg t).div ((hg t).fun_add hf) (smoothTransition.pos_denom t).ne'
  rw [show deriv smoothTransition t = _ from hd.deriv]
  simp only [Function.comp_apply]
  have ha : 0 < g t := expNegInvGlue.pos_of_pos ht.1
  have hb : 0 < g (1-t) := expNegInvGlue.pos_of_pos (sub_pos.mpr ht.2)
  have hp := ht.1
  have hn := sub_pos.mpr ht.2
  apply div_pos _ (by positivity)
  have h₁ : 0 < t⁻¹ ^ 2 * g t * g (1-t) := by positivity
  have h₂ : 0 < (1-t)⁻¹ ^ 2 * g (1-t) * g t := by positivity
  linarith

def scale (w : List Loop) (t : ℝ) := (2*(w.length:ℝ)+2)*t - (w.length/2+1)

def clock (w l : List Loop) (t : ℝ) :=
  smoothTransition (2*(scale w t - l.length)-1/2)

theorem scale_before {w : List Loop} {t : ℝ} (ht : t ≤ 1/4) : scale w t ≤ 0 := by
  unfold scale
  linarith [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2*w.length+2 by positivity)]

theorem scale_after {w : List Loop} {t : ℝ} (ht : 3/4 ≤ t) : (w.length:ℝ) ≤ scale w t := by
  unfold scale
  linarith [mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 2*w.length+2 by positivity)]

theorem clock_smooth (w l : List Loop) : ContDiff ℝ ∞ (clock w l) := by
  unfold clock scale
  fun_prop

theorem clock_mem (w l : List Loop) (t : ℝ) : clock w l t ∈ Picard.I :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem clock_running {w l : List Loop} {t : ℝ} (h : clock w l t ∈ Ioo (0:ℝ) 1) :
    0 < deriv (clock w l) t := by
  let f := fun u => 2*(scale w u - l.length)-1/2
  have ht : f t ∈ Ioo (0:ℝ) 1 := by
    constructor
    · by_contra! hn
      exact h.1.ne' (smoothTransition.zero_of_nonpos hn)
    · by_contra! hn
      exact h.2.ne (smoothTransition.one_of_one_le hn)
  have hf : HasDerivAt f (2*((2:ℝ)*w.length+2)) t := by
    simpa only [f,scale,mul_one] using
      (((((hasDerivAt_id' t).const_mul ((2:ℝ)*w.length+2)).sub_const
        ((w.length:ℝ)/2+1)).sub_const (l.length:ℝ)).const_mul 2).sub_const (1/2)
  have hd : ContDiff ℝ 1 smoothTransition := smoothTransition.contDiff
  have he := (hd.differentiable one_ne_zero (f t)).hasDerivAt.comp t hf
  change 0 < deriv (smoothTransition ∘ f) t
  rw [he.deriv]
  exact mul_pos (transition_positive ht) (by positivity)

end Stability.Period.Routing.Chart.Tube.Motion
