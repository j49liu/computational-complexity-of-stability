import Stability.Section08.Shadow
import Stability.Section08.TubeEntry

/-! # Uniform accumulated growth over all finite angular arcs -/
noncomputable section
namespace Stability.Uniform
open Set Real
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S Z : Set E} {A D : E → E} {W R : E → ℝ} {u : ℝ → E} {a b T : ℝ}

namespace Tube
variable (H : Tube S Z A D W R)
open intervalIntegral

def cap := H.M + H.K * H.error * (1/H.r)

theorem cap_nonneg : 0 ≤ H.cap :=
  add_nonneg H.bound (mul_nonneg (mul_nonneg H.slope H.error_nonneg) (one_div_pos.mpr H.pos).le)

private theorem inner_growth (hab : a ≤ b) (hs : ∀ t ∈ Icc a b, u t ∈ S)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (A (u t)) t)
    (hw : ∀ t ∈ Icc a b, W (u t) ≤ H.η * exp (-2*H.r*(t-a))) :
    (∫ s in a..b, R (u s)) ≤ H.cap := by
  obtain ⟨v,hv,hm,hg⟩ := H.shadow hab hs hu hw
  have hi : IntervalIntegrable (fun t => R (v t)) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact H.cont.comp_continuousOn hv
  have hi' : IntervalIntegrable (fun t => R (u t)) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact H.cont.comp_continuousOn (HasDerivAt.continuousOn hu)
  have he : Continuous (fun t => H.K * H.error * exp (-H.r*(t-a))) := by fun_prop
  have h := integral_mono_on hab hi' (hi.add (he.intervalIntegrable _ _)) hg
  rw [integral_add hi (he.intervalIntegrable _ _),integral_const_mul] at h
  exact h.trans (add_le_add hm (mul_le_mul_of_nonneg_left (H.integral_exp_bound a b)
    (mul_nonneg H.slope H.error_nonneg)))


theorem growth (ht : 0 ≤ T) (hs : ∀ t ∈ Icc 0 T, u t ∈ S)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (A (u t)) t) :
    (∫ t in (0:ℝ)..T, R (u t)) ≤ H.cap := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivAt (fun t => W (u t)) (fderiv ℝ W (u t) (A (u t))) t :=
    (H.smooth (u t)).hasFDerivAt.comp_hasDerivAt t (hu t ht)
  have hh := tube_entry ht H.depth H.pos (w := fun t => W (u t))
    (fun t h => (hd t h).differentiableAt)
    (fun t h he => by rw [(hd t h).deriv]; exact H.decrease _ (hs t h) he)
  have h₀ (a : ℝ) (ha : a ∈ Icc 0 T) (h : ∀ t ∈ Ico 0 a, H.η ≤ W (u t)) :
      (∫ t in (0:ℝ)..a, R (u t)) ≤ 0 := by
    rw [integral_of_le ha.1,← MeasureTheory.integral_Ico_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_nonpos measurableSet_Ico fun t h' =>
      H.outside _ (hs t ⟨h'.1,h'.2.le.trans ha.2⟩) (h t h')
  rcases hh with h | ⟨a,ha,hpre,hpost⟩
  · exact (h₀ T (right_mem_Icc.mpr ht) (fun t h' => h t ⟨h'.1,h'.2.le⟩)).trans H.cap_nonneg
  have hl : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right ha.2
  have hr : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  have hc := H.cont.comp_continuousOn (HasDerivAt.continuousOn hu)
  have hp := H.inner_growth ha.2 (fun t h => hs t (hr h)) (fun t h => hu t (hr h)) hpost
  rw [← integral_add_adjacent_intervals (b := a)]
  · exact (add_le_add (h₀ a ha hpre) hp).trans_eq (zero_add _)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ha.1]; exact hc.mono hl)
  · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ha.2]; exact hc.mono hr)

end Tube
end Stability.Uniform
