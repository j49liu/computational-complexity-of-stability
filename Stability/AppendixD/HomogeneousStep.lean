import Stability.AppendixD.PhaseStep

/-! # The homogeneous radial estimate

We discard the nonnegative loss on the upper side. This keeps that
estimate uniform when shrinking the parameter interval. Only the
launch estimate needs a quantitative upper bound on the loss.
-/
noncomputable section
namespace Stability.Isolation.ClockTime
open Real Set intervalIntegral Passage
variable {a b B ρ h H : ℝ} {θ p y : ℝ → ℝ} {W : Wave B}

theorem Interval.compare (s : Interval θ a b) {g : ℝ → ℝ} {A : ℝ} (hg : Continuous g)
    (hy : ContinuousOn y (Icc a b)) (hp : 0 ≤ A)
    (hd : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧
      v-g (θ t)*q ≤ A*q) :
    y b - y a - (∫ r in θ a..θ b, g r) ≤ 8*A := by
  let P := fun t => ∫ r in θ a..t, g r
  have hP (t) : HasDerivAt P (g t) t := integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have he : (y b-P (θ b)) - (y a-P (θ a)) ≤ A * (θ b-θ a) := by
    apply s.upper (y := fun t => y t-P (θ t)) (hy.sub (hc.comp_continuousOn s.cont))
    intro t ht
    obtain ⟨q,v,hq,hv,hl⟩ := hd t ht
    exact ⟨q,_,hq,hv.sub ((hP _).comp t hq),hl⟩
  have hA : A*(θ b - θ a) ≤ 8*A := by nlinarith [s.span,Real.pi_lt_four]
  simpa [P,sub_right_comm] using he.trans hA

theorem Phase.homogeneous (s : Phase θ p a b ρ W) (K : Wave B)
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧
      0 ≤ q ∧ v ≤ K.value (θ t) (p t)*q)
    (hh : 0 < h) (hu : 0 < H) (hs : Step (h*H) (p a) (p b))
    (small : 8*(2*B*(8*(B+ρ))) ≤ h/8)
    (avg : K.mean θ a b (p a) ≤ -h*cos (2*p a) + h/8) :
    HomTurn h H (p a) (p b) (y a) (y b) := by
  have hb := W.nonneg
  have hr := s.error
  have hd' : y b-y a-K.mean θ a b (p a) ≤ 8*(2*B*(8*(B+ρ))) := by
    apply s.arc.compare (K.cont (p a)) hy (by positivity)
    intro t ht
    obtain ⟨q,v,hq,hv,hq',he⟩ := hd t ht
    refine ⟨q,v,hq,hv,?_⟩
    have h₁ := (K.lip (θ t) (p a) (p t)).trans
      (mul_le_mul_of_nonneg_left (s.move (Ioo_subset_Icc_self ht)) (by positivity))
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp h₁).2 hq']
  exact ⟨hh,hu,hs,by linarith⟩

theorem Phase.lower (s : Phase θ p a b ρ W) (K : Wave B)
    (hy : ContinuousOn y (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ q v : ℝ, HasDerivAt θ q t ∧ HasDerivAt y v t ∧
      0 ≤ q ∧ K.value (θ t) (p t)*q - v ≤ ρ*q)
    (small : 8*(ρ+2*B*(8*(B+ρ))) ≤ h/8)
    (avg : -h*cos (2*p a) - h/8 ≤ K.mean θ a b (p a)) :
    -h*cos (2*p a) - h/4 ≤ y b - y a := by
  have hb := W.nonneg
  have hr := s.error
  have hd' : -y b- -y a- (∫ t in θ a..θ b, -K.value t (p a)) ≤ 8*(ρ+2*B*(8*(B+ρ))) := by
    apply s.arc.compare (y := -y) (K.cont (p a)).neg hy.neg (by positivity)
    intro t ht
    obtain ⟨q,v,hq,hv,hq',he⟩ := hd t ht
    refine ⟨q,-v,hq,hv.neg,?_⟩
    have h₁ := (K.lip (θ t) (p a) (p t)).trans
      (mul_le_mul_of_nonneg_left (s.move (Ioo_subset_Icc_self ht)) (by positivity))
    simp only [Pi.neg_apply]
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp h₁).1 hq']
  rw [integral_neg] at hd'
  unfold Wave.mean at avg
  linarith

end Stability.Isolation.ClockTime
