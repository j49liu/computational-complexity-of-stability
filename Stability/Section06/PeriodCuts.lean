import Stability.Section06.PeriodConnector

/-! # Ratio cuts on the two ovals

The coordinate of each ratio cut on the open positive-ordinate
half of a signed parametrization exists and is unique. The split
identity makes transversality a statement about the two radii. -/
noncomputable section
namespace Stability.Period
open Set Real Filter Topology

namespace Oval

theorem positive_point {s a : ℝ} (hs : s ≠ 0) (ha : 0 < a/s)
    (h : 4*(a^4/s^4) < 1) :
    ∃! t : ℝ, 0 < t ∧ 0 < ordinate t ∧ radius s t = a := by
  let y := √(1-4*(a^4/s^4))
  have hy : 0 < y := sqrt_pos.mpr (by linarith)
  have hy' : y^2 = 1-4*(a^4/s^4) := sq_sqrt (by linarith)
  have hp : 0 < a^4/s^4 := by rw [← div_pow]; positivity
  have hu : 0 < 1-y := by nlinarith
  let t := (1+y)/(1-y)
  have ht : 0 < t := by unfold t; positivity
  have he : ordinate t = y := by
    rw [ordinate,div_eq_iff (by positivity)]
    unfold t
    field_simp
    ring
  have hr : radius s t = a := by
    have hc := (chart ht hs).1
    rw [he] at hc
    simp [curve] at hc
    have heq : (radius s t / s)^4 = (a/s)^4 := by
      rw [div_pow,div_pow]
      linarith
    have hpos : 0 < radius s t / s := by
      rw [radius,show s*t^(1/4:ℝ)*(1+t)^(-1/2:ℝ)/s =
        t^(1/4:ℝ)*(1+t)^(-1/2:ℝ) by field_simp]
      positivity
    rw [show 4 = 2*2 from rfl,pow_mul,pow_mul] at heq
    exact (div_left_inj' hs).mp ((sq_eq_sq₀ hpos.le ha.le).mp ((sq_eq_sq₀ (sq_nonneg _) (sq_nonneg _)).mp heq))
  refine ⟨t,⟨ht,by rw [he]; exact hy,hr⟩,?_⟩
  rintro b ⟨hb,hb',hb''⟩
  have hc := (chart hb hs).1
  rw [hb''] at hc
  simp [curve] at hc
  have ho : ordinate b = y := (sq_eq_sq₀ hb'.le hy.le).mp (by linarith)
  rw [ordinate,div_eq_iff (by positivity)] at ho
  unfold t
  rw [eq_div_iff hu.ne']
  linarith

theorem radius_deriv_ne {s t : ℝ} (ht : 0 < t) (hy : 0 < ordinate t)
    (hs : s ≠ 0) : deriv (radius s) t ≠ 0 := by
  rw [ordinate] at hy
  have h : 1 < t := by
    have hp := (div_pos_iff_of_pos_right (by positivity : 0 < t+1)).mp hy
    linarith
  have hd := (((hasDerivAt_id' t).rpow_const (p := (1/4:ℝ)) (Or.inl ht.ne')).const_mul s).mul
    (((hasDerivAt_id' t).const_add 1).rpow_const (p := (-1/2:ℝ)) (Or.inl (by positivity)))
  change deriv (fun x => s*x^(1/4:ℝ)*(1+x)^(-1/2:ℝ)) t ≠ 0
  rw [show (fun x => s*x^(1/4:ℝ)*(1+x)^(-1/2:ℝ)) =
    (fun x => s*x^(1/4:ℝ)) * (fun x => (1+x)^(-1/2:ℝ)) from rfl,hd.deriv]
  rw [rpow_sub_one ht.ne',rpow_sub_one (by positivity : (1:ℝ)+t ≠ 0)]
  have h₁ : t^(1/4:ℝ) ≠ 0 := by positivity
  have h₂ : (1+t)^(-1/2:ℝ) ≠ 0 := by positivity
  field_simp
  apply div_ne_zero
  · apply mul_ne_zero _ (by linarith)
    exact mul_ne_zero (mul_ne_zero hs h₁) (by positivity)
  positivity

end Oval

theorem split_cut {r q y z : ℝ} (hy : curve 0 1 y (r^4)) (hz : curve 0 1 z (q^4/4))
    (hr : r ≠ 0) :
    splitLeft r q y z = 0 ↔ q^2 = 2*r^2 ∧ y = -z := by
  have h (hq : q^2 = 2*r^2) : splitLeft r q y z = 0 ↔ y = -z := by
    unfold splitLeft
    rw [hq,← mul_add,mul_eq_zero,or_iff_right (by positivity)]
    constructor <;> intro he <;> linarith
  constructor
  · intro hl
    have hq := (split_vanishes r q 0).mp (by rw [← split_identity hy hz,hl,zero_mul])
    exact ⟨hq,(h hq).mp hl⟩
  exact fun he => (h he.1).mpr he.2

theorem split_crossing {L D r q : ℝ → ℝ} {t dr dq : ℝ}
    (hL : DifferentiableAt ℝ L t) (hD : DifferentiableAt ℝ D t)
    (hr : HasDerivAt r dr t) (hq : HasDerivAt q dq t)
    (h : ∀ᶠ x in 𝓝 t, L x * D x = splitProduct (r x) (q x) 0)
    (hl : L t = 0)
    (hc : (r t ≠ 0 ∧ dr ≠ 0 ∧ dq = 0) ∨ (q t ≠ 0 ∧ dq ≠ 0 ∧ dr = 0)) :
    deriv L t ≠ 0 ∧ D t ≠ 0 := by
  have hh := ((hr.pow 4).const_mul 4).sub (hq.pow 4)
  have he := (hL.hasDerivAt.mul hD.hasDerivAt).unique (hh.congr_of_eventuallyEq (by
    filter_upwards [h] with x hx
    simpa [splitProduct] using hx))
  simp only [hl,zero_mul,add_zero,Nat.cast_ofNat,Nat.reduceSub] at he
  apply (mul_ne_zero_iff.mp _)
  rw [he]
  rcases hc with ⟨hr',hd,hq'⟩ | ⟨hq',hd,hr'⟩
  · simp [hq',hd,hr']
  simp [hr',hd,hq']

theorem no_dilation_cut {r q t : ℝ} (hr : Branch.Small 1 r) (hq : Branch.Small 4 q)
    (hn : q^2 ≠ 2*r^2) :
    splitLeft r q (Branch.height 1 t r) (Branch.height 4 t q) ≠ 0 := by
  intro h
  have hy := (hr.lift t).1
  have hz := (hq.lift t).1
  simp only [Branch.K,div_one] at hy hz
  exact hn ((split_vanishes r q _).mp (by rw [← split_identity hy hz,h,zero_mul]))

end Stability.Period

namespace Stability.Period.Oval
open Real Filter Topology

theorem lower_limit (s : ℝ) :
    Tendsto (fun t => (radius s t,ordinate t)) (𝓝[>] (0:ℝ)) (𝓝 (0,-1)) := by
  have hh : ContinuousAt (fun t => (radius s t,ordinate t)) 0 := by
    unfold radius ordinate
    fun_prop (disch := norm_num)
  simpa [radius,ordinate,Real.zero_rpow] using
    hh.continuousWithinAt (s := Set.Ioi (0:ℝ)) |>.tendsto

theorem invert {t : ℝ} (ht : 0 < t) (s : ℝ) :
    radius s t⁻¹ = radius s t ∧ ordinate t⁻¹ = -ordinate t := by
  constructor
  · unfold radius
    rw [show 1+t⁻¹ = (1+t)*t⁻¹ by field_simp; ring,
      Real.mul_rpow (by positivity) (by positivity)]
    calc
      _ = s * ((t⁻¹)^(1/4:ℝ)*(t⁻¹)^(-1/2:ℝ))*(1+t)^(-1/2:ℝ) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by positivity : 0 < t⁻¹),Real.inv_rpow ht.le,
          ← Real.rpow_neg ht.le]
        norm_num
  unfold ordinate
  field_simp
  ring

theorem upper_limit (s : ℝ) :
    Tendsto (fun t => (radius s t,ordinate t)) atTop (𝓝 (0,1)) := by
  have hh := (lower_limit s).comp tendsto_inv_atTop_nhdsGT_zero
  rw [nhds_prod_eq] at hh
  have h := hh.fst.prodMk_nhds hh.snd.neg
  simp only [neg_neg] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [(invert ht s).1,(invert ht s).2]

end Stability.Period.Oval
