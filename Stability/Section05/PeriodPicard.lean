import Stability.Section05.Calculus

/-! # Existence of transport on a whole compact interval

A conjugation by an exponential weight gives a contraction on the
Banach space of continuous paths. Clamping the integrand to the unit
interval gives ordinary two-sided derivatives even at the endpoints.
The result applies to time-dependent linear and affine equations. -/
noncomputable section
namespace Stability.Period.Picard
open Real Set MeasureTheory
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev I := Icc (0 : ℝ) 1

structure Regular (f : ℝ → E → E) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  cont : ∀ y : I → E, Continuous y → Continuous (fun t : I => f t (y t))
  lip : ∀ t ∈ I, ∀ x y, ‖f t x - f t y‖ ≤ K * ‖x-y‖

variable {f : ℝ → E → E} {K : ℝ}

private def integrand (f : ℝ → E → E) (K : ℝ) (y : C(I,E)) (s : ℝ) :=
  let t := projIcc (0:ℝ) 1 zero_le_one s
  f t (exp ((K+1)*t) • y t)

private theorem cont_integrand (h : Regular f K) (y : C(I,E)) :
    Continuous (integrand f K y) :=
  (h.cont (fun t => exp ((K+1)*t) • y t) (by fun_prop)).comp continuous_projIcc

private def primitive (f : ℝ → E → E) (K : ℝ) (x : E) (y : C(I,E)) (t : ℝ) :=
  x + ∫ s in (0:ℝ)..t, integrand f K y s

variable [CompleteSpace E]

private theorem primitive_deriv (h : Regular f K) (x : E) (y : C(I,E)) (t : ℝ) :
    HasDerivAt (primitive f K x y) (integrand f K y t) t := by
  have hc := cont_integrand h y
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add x

private def op (h : Regular f K) (x : E) (y : C(I,E)) : C(I,E) where
  toFun t := exp (-((K+1)*t)) • primitive f K x y t
  continuous_toFun := by
    have hp : Continuous (primitive f K x y) :=
      continuous_iff_continuousAt.mpr fun t => (primitive_deriv h x y t).continuousAt
    exact Continuous.smul (by fun_prop) (hp.comp continuous_subtype_val)

omit [CompleteSpace E] in
private theorem integral_estimate (h : Regular f K) (x : E) (v w : C(I,E)) (t : I) :
    ‖primitive f K x v t - primitive f K x w t‖ ≤
      K / (K+1) * exp ((K+1)*t) * ‖v-w‖ := by
  have hk := h.nonneg
  have hv := cont_integrand h v
  have hw := cont_integrand h w
  have ht := t.property.1
  rw [primitive,primitive,add_sub_add_left_eq_sub,← intervalIntegral.integral_sub
    (hv.intervalIntegrable _ _) (hw.intervalIntegrable _ _)]
  have hg : Continuous (fun s : ℝ => K * exp ((K+1)*s) * ‖v-w‖) := by fun_prop
  refine (intervalIntegral.norm_integral_le_integral_norm ht).trans <|
    (intervalIntegral.integral_mono_on ht ((hv.sub hw).norm.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) ?_).trans ?_
  · intro s hs
    have hs' : s ∈ I := ⟨hs.1,hs.2.trans t.property.2⟩
    simp only [Pi.sub_apply,integrand,projIcc_of_mem zero_le_one hs']
    refine (h.lip s hs' _ _).trans ?_
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((v-w).norm_coe_le_norm ⟨s,hs'⟩) (exp_pos _).le) hk
  · have hD (s : ℝ) : HasDerivAt (fun u => K/(K+1) * exp ((K+1)*u) * ‖v-w‖)
        (K * exp ((K+1)*s) * ‖v-w‖) s := by
      have he := ((hasDerivAt_id' s).const_mul (K+1)).exp
      convert! ((he.const_mul (K/(K+1))).mul_const ‖v-w‖) using 1
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
      (hg.intervalIntegrable _ _)]
    exact sub_le_self _ (by positivity)

private theorem contraction (h : Regular f K) (x : E) :
    ContractingWith ⟨K/(K+1),by have := h.nonneg; positivity⟩ (op h x) := by
  have hk := h.nonneg
  constructor
  · change K/(K+1) < 1
    rw [div_lt_one (by positivity)]
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (ContinuousMap.dist_le (C := K/(K+1)*dist v w) (by positivity)).mpr
  intro t
  change dist (exp (-((K+1)*t)) • primitive f K x v t)
    (exp (-((K+1)*t)) • primitive f K x w t) ≤ K/(K+1)*dist v w
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _),dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left (integral_estimate h x v w t) (exp_pos _).le).trans_eq ?_
  rw [exp_neg]
  field_simp

theorem exists_solution (h : Regular f K) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t ∈ I, HasDerivAt y (f t (y t)) t := by
  let v := (contraction h x).fixedPoint (op h x)
  have hv : op h x v = v := (contraction h x).fixedPoint_isFixedPt
  refine ⟨primitive f K x v,by simp [primitive],?_⟩
  intro t ht
  have he : exp (-((K+1)*t)) • primitive f K x v t = v ⟨t,ht⟩ :=
    congrArg (fun g : C(I,E) => g ⟨t,ht⟩) hv
  have hd := primitive_deriv h x v t
  simpa only [integrand,projIcc_of_mem zero_le_one ht,← he,smul_smul,
    ← exp_add,add_neg_cancel,exp_zero,one_smul] using hd

end Stability.Period.Picard
