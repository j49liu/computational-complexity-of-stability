import Stability.Section05.PeriodSplit

/-! # Identifying the two normalizations of the oval integral

On one quarter of the doubled trigonometric path the ordinate y
increases from −1 to 1. The substitution (1+y)/(1−y) parametrizes
the corresponding half oval on the positive real axis. -/
noncomputable section
namespace Stability.Period.OvalChange
open Real Set MeasureTheory Pull.Oval

def quarter := Ioo (0:ℝ) (1/4)
def time (x : ℝ) := (1 + y x) / (1 - y x)
def rate (x : ℝ) := 2 * (8*π*S x^3/L x)/(1-y x)^2

variable {x : ℝ}

theorem trig (hx : x ∈ quarter) : 0 < S x := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := hx.1
    positivity
  · linarith [mul_lt_mul_of_pos_left hx.2 Real.pi_pos]

theorem identity (x : ℝ) : 1 - y x ^ 2 = S x ^ 4 := by
  rw [y,mul_pow,neg_sq,C_sq,L_sq]
  ring

theorem bounds (hx : x ∈ quarter) : -1 < y x ∧ y x < 1 := by
  have h : y x ^ 2 < 1 := by linarith [identity x,pow_pos (trig hx) 4]
  exact abs_lt.mp (abs_lt_of_sq_lt_sq (by simpa using h) (by norm_num))

theorem time_pos (hx : x ∈ quarter) : 0 < time x := by
  obtain ⟨h₁,h₂⟩ := bounds hx
  exact div_pos (by linarith) (by linarith)

theorem time_deriv (hx : x ∈ quarter) : HasDerivAt time (rate x) x := by
  have h := (der 1 x).2
  have hn := (sub_pos.mpr (bounds hx).2).ne'
  convert! (h.const_add 1).div (h.const_sub 1) hn using 1
  unfold rate
  ring

theorem strict : StrictMonoOn time quarter := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (time_deriv hx).continuousAt.continuousWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(time_deriv h).deriv,rate]
  exact div_pos (by have := trig h; have := L_pos x; positivity)
    (sq_pos_of_ne_zero (sub_pos.mpr (bounds h).2).ne')

theorem left : y 0 = -1 := by norm_num [y,S,C,L]

theorem right : y (1/4) = 1 := by
  simp only [y,S,C,L,show 4*π*(1/4) = π by ring]
  simp

theorem onto : time '' quarter = Ioi 0 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact time_pos hx
  intro t ht
  have hp : 0 < t := ht
  have h₀ : -1 < (t-1)/(t+1) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  have h₁ : (t-1)/(t+1) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hc : Continuous y := continuous_iff_continuousAt.mpr fun z => (smooth 1 z).2.continuousAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (f:=y) (a:=0) (b:=1/4) (by norm_num)
    hc.continuousOn (show (t-1)/(t+1) ∈ Icc (y 0) (y (1/4)) from by
      rw [left,right]; exact ⟨h₀.le,h₁.le⟩)
  have hx' : x ∈ quarter := by
    refine ⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩
    · rintro rfl
      rw [left] at he
      exact h₀.ne he
    · intro heq
      subst x
      rw [right] at he
      exact h₁.ne' he
  refine ⟨x,hx',?_⟩
  rw [time,div_eq_iff (sub_pos.mpr (bounds hx').2).ne',he]
  field_simp
  ring

theorem radius (hx : x ∈ quarter) : Oval.radius 1 (time x) = width * S x := by
  have hp := time_pos hx
  have ht : Oval.radius 1 (time x)^4 = time x/(1+time x)^2 := by
    rw [Oval.radius,one_mul,mul_pow,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + time x)]
    norm_num
    field_simp
  apply (pow_left_inj₀ (by unfold Oval.radius; positivity)
    (mul_pos width_pos (trig hx)).le (by decide : 4 ≠ 0)).mp
  rw [ht,mul_pow,← identity,show width^4 = 1/4 by linarith [width_four]]
  have h₁ := sub_pos.mpr (bounds hx).2
  have h₂ : 0 < 1+time x := by positivity
  rw [div_eq_iff (sq_pos_of_pos h₂).ne']
  unfold time
  field_simp
  ring

theorem change (hx : x ∈ quarter) :
    rate x • Oval.density (time x) = width * density x := by
  have ht := Oval.pullback (time_pos hx) 1
  rw [one_mul,radius hx] at ht
  rw [smul_eq_mul,← ht,rate,density]
  have h₁ := sub_pos.mpr (bounds hx).2
  have h₂ : 0 < 1+y x := by linarith [(bounds hx).1]
  have h₃ := L_pos x
  unfold time
  field_simp
  linear_combination -(16 * width) * identity x


theorem integral :
    Oval.halfPeriod = width * (∫ x in (0:ℝ)..1/4, density x) := by
  have he := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f:=time) (f':=rate) (s:=quarter) measurableSet_Ioo
    (fun x hx => (time_deriv hx).hasDerivWithinAt) strict.monotoneOn Oval.density
  rw [onto] at he
  rw [Oval.halfPeriod,he,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => change ht)

theorem quarter_periodic : Function.Periodic density (1/4) := by
  intro t
  rw [density,density,L,L,S,S,show 4*π*(t+1/4) = 4*π*t+π by ring,
    Real.sin_add_pi,neg_sq]

theorem normalized : width * period = Oval.period := by
  have h := quarter_periodic.intervalIntegral_add_zsmul_eq 4 0
    (fun _ _ => continuous_density.intervalIntegrable _ _)
  norm_num [zsmul_eq_mul] at h
  rw [period,h,Oval.period,integral]
  ring

end Stability.Period.OvalChange
