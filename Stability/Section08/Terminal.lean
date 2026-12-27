import Mathlib.Analysis.ODE.Gronwall

/-! # A backward estimate for terminal errors

After reversing time, an exponential of rate r grows faster than the
Lipschitz term. We compare with a slightly larger exponential and take
the decreasing limit of its coefficient, including when C is zero. -/

noncomputable section
namespace Stability.Uniform
open Set Real Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : ℝ → E} {a b L r C : ℝ}

theorem terminal_estimate (_hab : a ≤ b) (hl : 0 ≤ L) (hr : L < r) (hc : 0 ≤ C)
    (hu : ∀ t ∈ Icc a b, DifferentiableAt ℝ u t)
    (hv : ∀ t ∈ Icc a b, DifferentiableAt ℝ v t)
    (he : ∀ t ∈ Icc a b, ‖deriv u t - deriv v t‖ ≤
      L * ‖u t - v t‖ + C * exp (-r*(t-a)))
    (hb : ‖u b - v b‖ ≤ C * exp (-r*(b-a))) :
    ∀ t ∈ Icc a b, ‖u t - v t‖ ≤ (C + C/(r-L)) * exp (-r*(t-a)) := by
  let y (s : ℝ) := u (b-s) - v (b-s)
  let d (s : ℝ) := -(deriv u (b-s) - deriv v (b-s))
  let w (s : ℝ) := exp (-r*((b-s)-a))
  have hgap := sub_pos.mpr hr
  have hm (s : ℝ) (hs : s ∈ Icc 0 (b-a)) : b-s ∈ Icc a b :=
    ⟨by linarith [hs.2], sub_le_self _ hs.1⟩
  have hy (s : ℝ) (hs : s ∈ Icc 0 (b-a)) : HasDerivAt y (d s) s := by
    have hd := (hu _ (hm s hs)).hasDerivAt.fun_sub (hv _ (hm s hs)).hasDerivAt
    simpa only [Function.comp_def, y, d, neg_smul, one_smul] using
      hd.scomp s ((hasDerivAt_id' s).const_sub b)
  have hw (s : ℝ) : HasDerivAt w (r * w s) s := by
    apply ((((hasDerivAt_id' s).const_sub b).sub_const a).const_mul (-r)).exp.congr_deriv
    unfold w
    ring
  have bound (K : ℝ) (hK : C < K) (s : ℝ) (hs : s ∈ Icc 0 (b-a)) :
      ‖y s‖ ≤ (K + C/(r-L)) * w s := by
    have h₀ : ‖y 0‖ ≤ (K + C/(r-L)) * w 0 := by
      have ha : C ≤ K + C/(r-L) := hK.le.trans (le_add_of_nonneg_right (by positivity))
      simpa [y, w] using hb.trans (mul_le_mul_of_nonneg_right ha (exp_pos _).le)
    have hcoef : L * (K + C/(r-L)) + C < (K + C/(r-L)) * r := by
      linarith only [div_mul_cancel₀ C hgap.ne', mul_pos hgap (hc.trans_lt hK)]
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
      (HasDerivAt.continuousOn hy)
      (fun z hz => (hy z (Ico_subset_Icc_self hz)).hasDerivWithinAt) h₀
      (fun z => (hw z).const_mul _) ?_ hs
    intro z hz heq
    have hd : ‖d z‖ ≤ L * ‖y z‖ + C * w z := by
      unfold d
      rw [norm_neg]
      exact he _ (hm z (Ico_subset_Icc_self hz))
    refine (hd.trans (add_le_add_left (mul_le_mul_of_nonneg_left heq.le hl) _)).trans_lt ?_
    rw [← mul_assoc, ← add_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hcoef (exp_pos _)
  intro t ht
  have hs : b-t ∈ Icc 0 (b-a) := ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hlim : ContinuousWithinAt (fun K => (K + C/(r-L)) * w (b-t)) (Ioi C) C := by
    fun_prop
  have h := ge_of_tendsto hlim.tendsto
    (eventually_mem_nhdsWithin.mono (fun K hK => bound K hK (b-t) hs))
  simpa only [y, w, sub_sub_cancel] using h

end Stability.Uniform
