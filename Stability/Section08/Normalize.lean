import Stability.Section08.Clock
import Stability.Section02.Homogeneous

/-! # Angular time along a cubic solution arc

The squared radius is the speed of the angular clock. We extend this
speed by its endpoint values, so the inverse clock has ordinary
derivatives at both ends of the interval, even for a singleton arc. -/
noncomputable section
namespace Stability.Uniform
open Filter Set Topology intervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → ℝ} {f : E → E} {v : ℝ → E} {T : ℝ}

def radialRate (Q : E → ℝ) (f : E → E) (x : E) :=
  fderiv ℝ Q x (f x) / 2

def angularField (Q : E → ℝ) (f : E → E) (x : E) :=
  f x - radialRate Q f x • x

theorem radialRate_scale (hQ : ContDiff ℝ 1 Q) (hs : ∀ (c : ℝ) x, Q (c • x) = c^2 * Q x)
    (hf : Homogeneous 3 f) (c : ℝ) (x : E) :
    radialRate Q f (c • x) = c^4 * radialRate Q f x := by
  let z (t : ℝ) := x + t • f x
  have hz : HasDerivAt z (f x) 0 := by
    simpa [z] using (((hasDerivAt_id' (0:ℝ)).smul_const (f x)).const_add x)
  have h₁ : HasDerivAt (fun t => Q (c • z t))
      (fderiv ℝ Q (c • z 0) (c • f x)) 0 :=
    (hQ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ (hz.fun_const_smul c)
  have h₂ : HasDerivAt (fun t => Q (c • z t))
      (c^2 * fderiv ℝ Q (z 0) (f x)) 0 := by
    simp only [hs]
    exact ((hQ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ hz).const_mul _
  have h := h₁.unique h₂
  rw [show z 0 = x by simp [z]] at h
  rw [radialRate,radialRate,hf c,pow_succ,mul_smul,map_smul,smul_eq_mul,h]
  ring

theorem normalized_deriv (hQ : ContDiff ℝ 1 Q) (hs : ∀ (c : ℝ) x, Q (c • x) = c^2 * Q x)
    (hf : Homogeneous 3 f) {t : ℝ} (hv : HasDerivAt v (f (v t)) t) (hp : 0 < Q (v t)) :
    HasDerivAt (fun s => (Real.sqrt (Q (v s)))⁻¹ • v s)
      (Q (v t) • angularField Q f ((Real.sqrt (Q (v t)))⁻¹ • v t)) t := by
  have hq : HasDerivAt (fun s => Q (v s)) (fderiv ℝ Q (v t) (f (v t))) t :=
    (hQ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hv
  have hr := Real.sqrt_pos_of_pos hp
  have he := Real.sq_sqrt hp.le
  apply (((hq.sqrt hp.ne').fun_inv hr.ne').fun_smul hv).congr_deriv
  rw [angularField,radialRate_scale hQ hs hf,hf _ (v t),radialRate,smul_sub,smul_smul,
    smul_smul,smul_smul,sub_eq_add_neg,← neg_smul]
  generalize Real.sqrt (Q (v t)) = r at hr he ⊢
  rw [← he]
  congr 2 <;> field_simp


theorem normalize_arc (hQ : ContDiff ℝ 1 Q) (hs : ∀ (c : ℝ) x, Q (c • x) = c^2 * Q x)
    (hf : Homogeneous 3 f) (hT : 0 ≤ T)
    (hv : ∀ t ∈ Icc 0 T, HasDerivAt v (f (v t)) t)
    (hp : ∀ t ∈ Icc 0 T, 0 < Q (v t)) :
    ∃ (U : ℝ) (u : ℝ → E), 0 ≤ U ∧ (∀ t ∈ Icc 0 U, Q (u t) = 1) ∧
      (∀ t ∈ Icc 0 U, HasDerivAt u (angularField Q f (u t)) t) ∧
      ∀ b : E → ℝ, Continuous b →
        (∫ s in (0:ℝ)..T, Q (v s) * b ((Real.sqrt (Q (v s)))⁻¹ • v s)) =
          ∫ t in (0:ℝ)..U, b (u t) := by
  let clamp (s : ℝ) := max 0 (min T s)
  have hm (s) : clamp s ∈ Icc 0 T := ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  let c (s) := Q (v (clamp s))
  have hc : Continuous c := hQ.continuous.comp
    ((HasDerivAt.continuousOn hv).comp_continuous (by unfold clamp; fun_prop) hm)
  have hcpos (s) : 0 < c s := hp _ (hm s)
  have he (s) (h : s ∈ Icc 0 T) : c s = Q (v s) := by
    simp only [c,clamp,min_eq_right h.2,max_eq_right h.1]
  let τ := Function.invFun (clock c)
  have hτ : Function.LeftInverse τ (clock c) :=
    Function.leftInverse_invFun (clock_mono hc hcpos).injective
  let w (s) := (Real.sqrt (Q (v s)))⁻¹ • v s
  let u := w ∘ τ
  have hu (s) : u (clock c s) = w s := congrArg w (hτ s)
  have hd (s) (h : s ∈ Icc 0 T) :
      HasDerivAt u (angularField Q f (u (clock c s))) (clock c s) := by
    have hclock : HasStrictDerivAt (clock c) (c s) s :=
      hasStrictDerivAt_of_hasDerivAt_of_continuousAt
        (Eventually.of_forall (clock_deriv hc)) hc.continuousAt
    have hi := (hclock.to_local_left_inverse (hcpos s).ne' (Eventually.of_forall hτ)).hasDerivAt
    have hw : HasDerivAt w (c s • angularField Q f (w s)) s := by
      rw [he _ h]
      exact normalized_deriv hQ hs hf (hv s h) (hp s h)
    rw [hu]
    simpa only [inv_smul_smul₀ (hcpos s).ne'] using
      hw.scomp_of_eq (clock c s) hi (hτ s).symm
  have hcover (t) (ht : t ∈ Icc 0 (clock c T)) : ∃ s ∈ Icc 0 T, clock c s = t := by
    apply intermediate_value_Icc hT (fun s _ => (clock_deriv hc s).continuousAt.continuousWithinAt)
    simpa using ht
  refine ⟨clock c T,u,clock_nonneg hc hcpos hT,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs',rfl⟩ := hcover _ ht
    rw [hu]
    unfold w
    rw [hs,inv_pow,Real.sq_sqrt (hp s hs').le,inv_mul_cancel₀ (hp s hs').ne']
  · intro t ht
    obtain ⟨s,hs',rfl⟩ := hcover _ ht
    exact hd s hs'
  intro b hb
  have hg : ContinuousOn (b ∘ u) (clock c '' uIcc 0 T) := by
    rw [uIcc_of_le hT]
    rintro _ ⟨s,hs',rfl⟩
    exact (hb.continuousAt.comp (hd s hs').continuousAt).continuousWithinAt
  have hi := integral_comp_mul_deriv' (a := 0) (b := T) (f := clock c) (f' := c) (g := b ∘ u)
    (fun s _ => clock_deriv hc s) hc.continuousOn hg
  rw [clock_zero] at hi
  refine Eq.trans (integral_congr ?_) hi
  rw [uIcc_of_le hT]
  intro s hs'
  simp only [Function.comp_apply,hu,he _ hs',w,mul_comm]

end Stability.Uniform

