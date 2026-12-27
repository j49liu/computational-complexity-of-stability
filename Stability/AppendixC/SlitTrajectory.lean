import Stability.AppendixC.SlitSeparation

/-! # The lifted affine trajectory

The logarithmic coordinate is obtained by integrating the velocity
of ζ divided by ζ. This avoids choosing an argument anew at each turn. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology Turns MeasureTheory
open Complex (I)
open scoped ComplexConjugate

variable {p q C δ : ℝ} {F J : ℂ → ℂ} {w v W ζ : ℝ → ℂ} {s u : ℝ → ℝ}

theorem zero_derivative (hd : ∀ t, 0 ≤ t → HasDerivAt W 0 t)
    (t : ℝ) (ht : 0 ≤ t) : W t = W 0 := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
    (C := 0) (f := W) (f' := fun _ => 0)
    (fun x hx => (hd x hx.1).hasDerivWithinAt) (fun x _ => by simp)
    t (right_mem_Icc.mpr ht)
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h

theorem lift (hv : ContinuousOn v (Ici 0)) (hz : ζ 0 ≠ 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt ζ (ζ t * v t) t) :
    ∃ w : ℝ → ℂ, (w 0).im ≤ 0 ∧
      (∀ t, 0 ≤ t → HasDerivAt w (v t) t) ∧
      (∀ t, 0 ≤ t → Complex.exp (w t) = ζ t) := by
  let V := fun t : ℝ => v (max 0 t)
  have hc : Continuous V := hv.comp_continuous (by fun_prop) (fun t => mem_Ici.mpr (le_max_left _ _))
  let w := fun t : ℝ => Complex.log (ζ 0) - period + ∫ x in (0:ℝ)..t, V x
  have hw : ∀ t, 0 ≤ t → HasDerivAt w (v t) t := by
    intro t ht
    have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) (hc.continuousAt)
    rw [show V t = v t by simp [V,ht]] at h
    exact h.const_add _
  have hw₀ : w 0 = Complex.log (ζ 0) - period := by simp [w]
  have he : Complex.exp (w 0) = ζ 0 := by
    rw [hw₀,Complex.exp_sub,period,Complex.exp_two_pi_mul_I,div_one,Complex.exp_log hz]
  refine ⟨w,?_,hw,fun t ht => ?_⟩
  · rw [hw₀,Complex.sub_im,Complex.log_im,period,Complex.mul_I_im]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.re_ofNat]
    linarith [Complex.arg_le_pi (ζ 0),pi_pos]
  have hq : ∀ x, 0 ≤ x → HasDerivAt (fun y => ζ y / Complex.exp (w y)) 0 x := by
    intro x hx
    convert (hd x hx).div (hw x hx).cexp (Complex.exp_ne_zero _) using 1
    ring
  have hh := zero_derivative hq t ht
  rw [he,div_self hz,div_eq_iff (Complex.exp_ne_zero _),one_mul] at hh
  exact hh.symm

theorem im_deriv {t : ℝ} (h : HasDerivAt w (v t) t) :
    HasDerivAt (fun x => (w x).im) (v t).im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

theorem variation (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hw : ∀ t, 0 ≤ t → HasDerivAt w (v t) t)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W
      (((p + (strength q:ℂ) * Complex.exp (-w t))*W t + forcing q F (w t))*v t) t) :
    ∃ κ : ℂ, ∀ t, 0 ≤ t → W t = H p q (w t) * (J (w t) + κ) := by
  let U := fun z => H p q z * J z
  let A := fun t => (W t - U (w t)) / H p q (w t)
  have ha : ∀ t, 0 ≤ t → HasDerivAt A 0 t := by
    intro t ht
    have h₁ := (solution hJ _).comp t (hw t ht)
    have h₂ := (H_deriv p q _).comp t (hw t ht)
    convert ((hW t ht).sub h₁).div h₂ (H_ne p q _) using 1
    · rfl
    simp only [Function.comp_apply,Pi.sub_apply]
    ring
  refine ⟨A 0,fun t ht => ?_⟩
  have he : W t - H p q (w t) * J (w t) = A 0 * H p q (w t) :=
    (div_eq_iff (H_ne p q _)).mp (zero_derivative ha t ht)
  linear_combination he

theorem trajectory (hv : ContinuousOn v (Ici 0)) (hz : ζ 0 ≠ 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt ζ (ζ t * v t) t)
    (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W
      (((p + (strength q:ℂ) / ζ t)*W t + ((1-q:ℝ):ℂ) * (1-I*F (ζ t)))*v t) t) :
    ∃ (w : ℝ → ℂ) (κ : ℂ), (w 0).im ≤ 0 ∧
      (∀ t, 0 ≤ t → HasDerivAt (fun y => (w y).im) (v t).im t) ∧
      (∀ t, 0 ≤ t → exp (w t).re = ‖ζ t‖) ∧
      (∀ t, 0 ≤ t → W t = H p q (w t) * (J (w t) + κ)) := by
  obtain ⟨w,hw₀,hw,he⟩ := lift hv hz hd
  obtain ⟨κ,hκ⟩ := variation (W := W) hJ hw (by
    intro t ht
    rw [forcing,Complex.exp_neg,he t ht,← div_eq_mul_inv]
    exact hW t ht)
  exact ⟨w,κ,hw₀,fun t ht => im_deriv (v := v) (hw t ht),
    fun t ht => by rw [← Complex.norm_exp,he t ht],hκ⟩

theorem split_turn (w : ℂ) (j : ℕ) :
    logPoint w.re (w.im - 2*π*j) + j * period = w := by
  unfold logPoint period
  push_cast
  linear_combination Complex.re_add_im w

/-- The noninteger exclusion with no assumption on the turn formula.
Here v is the logarithmic velocity of ζ. -/
theorem annulus_exclusion (h : Small p q) (hp : ∀ n : ℤ, p ≠ n)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hr : ∀ z, F (conj z) = conj (F z)) (hc : C ∈ Icc (0:ℝ) (2+1/1000))
    (hδ : 0 < δ) (hs : ∀ t, 0 ≤ t → δ ≤ s t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt s (radial q C (s t) (u t)) t)
    (hu : ∀ t, 0 ≤ t → u t = (1-q)/(1+‖W t‖^2))
    (hv : ContinuousOn v (Ici 0)) (hω : ∀ t, 0 ≤ t → (v t).im ∈ Icc (1/2:ℝ) 1)
    (hz : ∀ t, 0 ≤ t → ‖ζ t‖ ∈ Icc (q^4/5) (4*q^4))
    (hdz : ∀ t, 0 ≤ t → HasDerivAt ζ (ζ t * v t) t)
    (hW : ∀ t, 0 ≤ t → HasDerivAt W
      (((p + (strength q:ℂ) / ζ t)*W t + ((1-q:ℝ):ℂ) * (1-I*F (ζ t)))*v t) t) :
    False := by
  have hq := h.qpos
  have hz₀ : ζ 0 ≠ 0 := norm_pos_iff.mp ((show 0 < q^4/5 by positivity).trans_le
    (hz 0 le_rfl).1)
  obtain ⟨J,hJ,hb⟩ := small_primitive h hF hf
  obtain ⟨D,hD⟩ := shift hp hJ
  obtain ⟨w,κ,hw₀,hw,he,hκ⟩ := trajectory hv hz₀ hdz hJ hW
  refine noninteger_exclusion (κ := κ-D) hp h.pos.le h.ple.le hq h.small hc hδ hs ?_ hd
    hw₀ hw hω (separation h hp hJ hr hb hD) ?_
  · intro t ht
    rw [hu t ht,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖W t‖]
  intro j t ht hθ
  let y := logPoint (w t).re ((w t).im - 2*π*j)
  have h₁ := hz t ht
  rw [← he t ht] at h₁
  refine ⟨exp (w t).re,H p q y * J y,H p q y,h₁.1,h₁.2,
    onStrip h hF hf hJ hb _ h₁.2 _ (Ioo_subset_Icc_self hθ),H_logPoint _ _ _ _,?_⟩
  have ht' := turn_formula hD q κ y j
  rw [show y+j*period=w t from split_turn _ _] at ht'
  rw [hu t ht,hκ t ht,ht']

end Stability.Slit
