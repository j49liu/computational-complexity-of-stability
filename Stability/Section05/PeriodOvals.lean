import Stability.Section05.PeriodLoop
import Stability.Section06.PeriodChart

/-! # Oval translations for the two stack operations

Use t=Z−1 on each half of the oval. The two halves have opposite
signs of r and are traversed in opposite directions. Their contributions
to the first component of the translation therefore add. -/
noncomputable section
namespace Stability.Period.Oval
open Real Filter Set Topology MeasureTheory

def radius (s t : ℝ) := s*t^(1/4:ℝ)*(1+t)^(-1/2:ℝ)
def ordinate (t : ℝ) := (t-1)/(t+1)

theorem chart {t s : ℝ} (ht : 0 < t) (hs : s ≠ 0) :
    let k := radius s t ^ 4 / s^4
    curve 0 1 (ordinate t) k ∧ (1 + ordinate t)/(2*k) = t+1 := by
  have h : radius s t ^ 4 / s^4 = t/(1+t)^2 := by
    rw [radius,mul_pow,mul_pow,← Real.rpow_mul_natCast ht.le,
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1+t)]
    norm_num
    field_simp
  simp only [h,curve,ordinate]
  constructor <;> field_simp <;> ring

theorem scales : (1:ℝ)^4 = 1 ∧ (√2)^4 = 4 := by
  refine ⟨by norm_num,?_⟩
  rw [show 4 = 2*2 by rfl, pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def density (t : ℝ) := t^(-3/4:ℝ)*(1+t)^(-1/2:ℝ)

theorem pullback {t : ℝ} (ht : 0 < t) (s : ℝ) :
    radius s t / t = s*density t := by
  unfold radius density
  rw [show (-3/4:ℝ) = 1/4-1 by norm_num, Real.rpow_sub_one ht.ne']
  ring

theorem density_pos {t : ℝ} (ht : 0 < t) : 0 < density t := by
  unfold density
  positivity

theorem density_integrable : IntegrableOn density (Ioi 0) := by
  have hm : AEStronglyMeasurable density volume := by
    unfold density
    exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun t => t^(-3/4:ℝ)) (Ioc (0:ℝ) 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -3/4)).1
    apply Integrable.mono' h hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp : 0 < t := ht.1
    rw [Real.norm_eq_abs,abs_of_pos (density_pos hp),density]
    apply mul_le_of_le_one_right (by positivity)
    simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith : 1 ≤ 1+t)
      (by norm_num : (-1/2:ℝ) ≤ 0)
  · have h : IntegrableOn (fun t => t^(-5/4:ℝ)) (Ioi (1:ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    apply Integrable.mono' h hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_eq_abs,abs_of_pos (density_pos hp),density,
      show (-5/4:ℝ) = -3/4 + -1/2 by norm_num,Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp (by linarith)
      (by norm_num)) (by positivity)

def halfPeriod : ℝ := ∫ t in Ioi (0:ℝ), density t

theorem halfPeriod_pos : 0 < halfPeriod := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi 0)] density := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (density_pos ht).le
  apply (setIntegral_pos_iff_support_of_nonneg_ae h density_integrable).mpr
  rw [inter_eq_self_of_subset_right
    (show Ioi 0 ⊆ Function.support density from fun t ht => (density_pos ht).ne'),
    Real.volume_Ioi]
  exact ENNReal.zero_lt_top

def period := 4 * halfPeriod

theorem period_pos : 0 < period := mul_pos (by norm_num) halfPeriod_pos

/-- A branch solution in the local variable t, with value x at t=0
and limit y at infinity. The first row is r dF/F with F=t. -/
def Half (s x y : ℝ) : Prop :=
  ∃ X : ℝ → ℝ, X 0 = x ∧ ContinuousWithinAt X (Ici 0) 0 ∧
    (∀ t ∈ Ioi 0, HasDerivAt X (radius s t / t) t) ∧ Tendsto X atTop (𝓝 y)

theorem Half.change {s x y : ℝ} (h : Half s x y) : y-x = s*halfPeriod := by
  obtain ⟨X,rfl,hc,hd,ht⟩ := h
  have hg : ∀ t ∈ Ioi 0, HasDerivAt X (s*density t) t := by
    intro t h
    rw [← pullback h]
    exact hd t h
  rw [← integral_Ioi_of_hasDerivAt_of_tendsto hc hg
    (density_integrable.const_mul s) ht, integral_const_mul]
  rfl

/-- The s-oval twice, with the negative branch followed from infinity
to zero, has translation s times the first doubled period. -/
theorem doubled {s x a b c y : ℝ}
    (ha : Half s x a) (hb : Half (-s) b a) (hc : Half s b c) (hd : Half (-s) y c) :
    y = x+s*period := by
  unfold period
  linarith [ha.change,hb.change,hc.change,hd.change]

end Stability.Period.Oval


namespace Stability.Period

/-- The real loop and the two doubled ovals give the three positive
generators of the word action, conditional on the contour relations.
The base point has first coordinate P in the affine frame. -/
theorem RealLoop.actions {x y w z : ℝ → ℝ} (h : RealLoop x y w z)
    {U W J : Pole.M} (hu : Pole.BasedLoop (Pole.atFinite Complex.I) U)
    (hw : Pole.BasedLoop (Pole.atFinite (-Complex.I)) W)
    (hj : Pole.BasedLoop Pole.atInfinity J) (hj' : U * W * J = 1)
    (hgauge : ((x 1 + z 1 : ℝ) : ℂ) = -((U * W) * (W * U)).trace) (P : ℝ) :
    ∃ a : Actions, a.P = P ∧ a.p = Oval.period ∧
      (∀ X : ℝ × ℝ, a.step X .base =
        (P+x 1*(X.1-P)+w 1*X.2, y 1*(X.1-P)+z 1*X.2)) ∧
      (∀ (s l m n o r q : ℝ) (k : Loop), (k = .first ∧ s = 1 ∨ k = .second ∧ s = √2) →
        Oval.Half s l m → Oval.Half (-s) n m → Oval.Half s n o → Oval.Half (-s) r o →
        a.step (l,q) k = (r,q)) := by
  obtain ⟨hx,hz,hbc,_,hy⟩ := h.entries hu hw hj hj' hgauge
  refine ⟨⟨P,Oval.period,w 1,y 1,Oval.period_pos,hy,hbc⟩,rfl,rfl,?_,?_⟩
  · intro X
    rw [hx,hz]
    rfl
  · intro s l m n o r q k hk ha hb hc hd
    rw [Oval.doubled ha hb hc hd]
    rcases hk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Actions.step]

end Stability.Period
