import Mathlib

/-! Leading displacements under composition and inversion in Lemma 3.3.
For the commutator, strict differentiability of the normalized
displacements controls evaluation at two moving base points. -/
noncomputable section
namespace Stability.Pulses
open Filter Topology Asymptotics

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transport a scaled displacement through a strictly differentiable
map, with both initial and final points depending on the parameter. -/
theorem scaled_difference {α : Type} {l : Filter α} {k : α → ℝ}
    {p q : α → E} {x v : E} {g : E → F} {D : E →L[ℝ] F}
    (hg : HasStrictFDerivAt g D x)
    (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 x))
    (hv : Tendsto (fun t => k t • (p t - q t)) l (𝓝 v)) :
    Tendsto (fun t => k t • (g (p t) - g (q t))) l (𝓝 (D v)) := by
  have ho := (isBigO_refl k l).smul_isLittleO (hg.isLittleO.comp_tendsto (hp.prodMk_nhds hq))
  have hz := (ho.trans_isBigO (hv.isBigO_one ℝ)).tendsto_zero_of_tendsto tendsto_const_nhds
  have h := hz.add (D.continuous.continuousAt.tendsto.comp hv)
  simp only [Function.comp_def,map_smul,zero_add] at h
  simpa only [smul_sub,sub_add_cancel] using h

def step (U : ℝ × E → E) (a : ℕ) (ε : ℝ) (x : E) := x + ε^a • U (ε,x)

variable {U V : ℝ × E → E} {a b : ℕ} {x : E}
  {DU DV : (ℝ × E) →L[ℝ] E}

theorem step_limit (ha : 0 < a) (hu : ContinuousAt U (0,x)) {p : ℝ → E}
    (hp : Tendsto p (𝓝 (0:ℝ)) (𝓝 x)) :
    Tendsto (fun ε => step U a ε (p ε)) (𝓝 0) (𝓝 x) := by
  have h := hp.add ((tendsto_id.pow a).smul (hu.tendsto.comp (tendsto_id.prodMk_nhds hp)))
  simpa only [step,id_eq,Function.comp_def,zero_pow ha.ne',zero_smul,add_zero] using h

theorem step_self_limit (ha : 0 < a) (hu : ContinuousAt U (0,x)) :
    Tendsto (fun ε => (ε,step U a ε x)) (𝓝 0) (𝓝 (0,x)) :=
  tendsto_id.prodMk_nhds (step_limit ha hu tendsto_const_nhds)

theorem step_scaled (hu : ContinuousAt U (0,x)) (a : ℕ) :
    Tendsto (fun ε => (ε^a)⁻¹ • (((ε,step U a ε x) : ℝ × E) - (ε,x)))
      (𝓝[≠] 0) (𝓝 (0,U (0,x))) := by
  have h : Tendsto (fun ε => U (ε,x)) (𝓝 (0:ℝ)) (𝓝 (U (0,x))) :=
    hu.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  apply (tendsto_const_nhds.prodMk_nhds (h.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε^a ≠ 0 := pow_ne_zero _ hε
  ext <;> simp [step,smul_smul,hne]

theorem step_difference (ha : 0 < a)
    (hu : ContinuousAt U (0,x)) (hv : HasStrictFDerivAt V DV (0,x)) :
    Tendsto (fun ε => (ε^a)⁻¹ • (V (ε,step U a ε x) - V (ε,x)))
      (𝓝[≠] 0) (𝓝 (DV (0,U (0,x)))) :=
  scaled_difference hv ((step_self_limit ha hu).mono_left nhdsWithin_le_nhds)
    ((tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    (step_scaled hu a)

/-- The first nonzero difference of the two compositions is the Lie
bracket. The two orders a and b need not agree. -/
theorem bracket_difference (ha : 0 < a) (hb : 0 < b)
    (hu : HasStrictFDerivAt U DU (0,x)) (hv : HasStrictFDerivAt V DV (0,x)) :
    Tendsto (fun ε => (ε^(a+b))⁻¹ • (step V b ε (step U a ε x) -
          step U a ε (step V b ε x)))
      (𝓝[≠] 0) (𝓝 (DV (0,U (0,x)) - DU (0,V (0,x)))) := by
  apply ((step_difference ha hu.continuousAt hv).sub
    (step_difference hb hv.continuousAt hu)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε ≠ 0 := hε
  rw [pow_add]
  unfold step
  rw [show x + ε^a • U (ε,x) + ε^b • V (ε,x + ε^a • U (ε,x)) -
      (x + ε^b • V (ε,x) + ε^a • U (ε,x + ε^b • V (ε,x))) =
      ε^b • (V (ε,x + ε^a • U (ε,x)) - V (ε,x)) -
        ε^a • (U (ε,x + ε^b • V (ε,x)) - U (ε,x)) by simp only [smul_sub]; abel]
  rw [smul_sub ((ε ^ a * ε ^ b)⁻¹), smul_smul, smul_smul,
    show (ε ^ a * ε ^ b)⁻¹ * ε ^ b = (ε^a)⁻¹ by field_simp,
    show (ε ^ a * ε ^ b)⁻¹ * ε ^ a = (ε^b)⁻¹ by field_simp]


theorem pair_scaled {n : ℕ} {p q : ℝ → E} {v : E}
    (h : Tendsto (fun ε => (ε^n)⁻¹ • (p ε - q ε)) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun ε => (ε^n)⁻¹ • (((ε,p ε) : ℝ × E) - (ε,q ε)))
      (𝓝[≠] 0) (𝓝 (0,v)) := by
  apply (tendsto_const_nhds.prodMk_nhds h).congr
  intro ε
  ext <;> simp

theorem identity_slice {H : ℝ × E → E} {D : (ℝ × E) →L[ℝ] E}
    (hH : HasFDerivAt H D (0,x)) (hId : ∀ z, H (0,z) = z) (v : E) : D (0,v) = v := by
  have hc := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk hc
  have hH' : HasFDerivAt H D ((fun t : ℝ => ((0:ℝ),x + t • v)) 0) := by
    simpa using hH
  have h := hH'.comp_hasDerivAt (0:ℝ) hd
  simp only [Function.comp_def,hId,one_smul] at h hc
  exact h.unique hc

/-- Inverting the reverse composition preserves the leading bracket.
H depends on the small parameter and equals the identity at zero. -/
theorem commutator_limit {H : ℝ × E → E} {D : (ℝ × E) →L[ℝ] E}
    (ha : 0 < a) (hb : 0 < b)
    (hu : HasStrictFDerivAt U DU (0,x)) (hv : HasStrictFDerivAt V DV (0,x))
    (hH : HasStrictFDerivAt H D (0,x)) (hId : ∀ z, H (0,z) = z)
    (hinv : ∀ᶠ ε in 𝓝[≠] (0:ℝ), H (ε, step U a ε (step V b ε x)) = x) :
    Tendsto (fun ε => (ε^(a+b))⁻¹ • (H (ε, step V b ε (step U a ε x)) - x))
      (𝓝[≠] 0) (𝓝 (DV (0,U (0,x)) - DU (0,V (0,x)))) := by
  have hp := tendsto_id.prodMk_nhds (step_limit hb hv.continuousAt
    (step_limit ha hu.continuousAt tendsto_const_nhds))
  have hq := tendsto_id.prodMk_nhds (step_limit ha hu.continuousAt
    (step_limit hb hv.continuousAt tendsto_const_nhds))
  have h := scaled_difference hH (hp.mono_left nhdsWithin_le_nhds)
    (hq.mono_left nhdsWithin_le_nhds) (pair_scaled (bracket_difference ha hb hu hv))
  rw [identity_slice hH.hasFDerivAt hId] at h
  apply h.congr'
  filter_upwards [hinv] with ε he
  simp only [id_eq,he]


/-- Concatenation at equal order adds the two leading displacements. -/
theorem sum_limit (ha : 0 < a) (hu : ContinuousAt U (0,x)) (hv : ContinuousAt V (0,x)) :
    Tendsto (fun ε => (ε^a)⁻¹ • (step V a ε (step U a ε x) - x))
      (𝓝[≠] 0) (𝓝 (U (0,x) + V (0,x))) := by
  have hp := hu.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hq := hv.tendsto.comp (step_self_limit ha hu)
  apply ((hp.add hq).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε^a ≠ 0 := pow_ne_zero _ hε
  simp only [step,Function.comp_def,id_eq]
  rw [add_assoc,add_sub_cancel_left,← smul_add,inv_smul_smul₀ hne]

/-- Fixed change of coordinates. Set g to the inverse map and x to
the image of the starting point in the new coordinates. -/
theorem pullback_limit (ha : 0 < a) (hu : ContinuousAt U (0,x))
    {g : E → F} {D : E →L[ℝ] F} (hg : HasStrictFDerivAt g D x) :
    Tendsto (fun ε => (ε^a)⁻¹ • (g (step U a ε x) - g x))
      (𝓝[≠] 0) (𝓝 (D (U (0,x)))) := by
  apply scaled_difference hg
    ((step_limit ha hu tendsto_const_nhds).mono_left nhdsWithin_le_nhds) tendsto_const_nhds
  apply ((hu.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
    nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ε^a ≠ 0 := pow_ne_zero _ hε
  simp [step,smul_smul,hne]

/-- Match orders by substituting a positive integral power. -/
theorem power_limit {p : ℝ → E} {v : E} (hb : 0 < b)
    (h : Tendsto (fun ε => (ε^a)⁻¹ • (p ε - x)) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun ε => (ε^(a*b))⁻¹ • (p (ε^b) - x)) (𝓝[≠] 0) (𝓝 v) := by
  have ht : Tendsto (fun ε : ℝ => ε^b) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa [zero_pow hb.ne'] using ((tendsto_id (α := ℝ) (x := 𝓝 0)).pow b).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact pow_ne_zero b hε
  simpa only [Function.comp_def,Nat.mul_comm a b,pow_mul] using h.comp ht


private theorem analytic_dslope {f : ℝ → E} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem factor_limit {f : ℝ → E} {v : E} (hf : AnalyticAt ℝ f 0)
    (h : Tendsto (fun ε => (ε^a)⁻¹ • f ε) (𝓝[≠] 0) (𝓝 v)) :
    ∃ g : ℝ → E, AnalyticAt ℝ g 0 ∧ g 0 = v ∧ ∀ ε, f ε = ε^a • g ε := by
  induction a generalizing f with
  | zero =>
    simp only [pow_zero,inv_one,one_smul] at h
    exact ⟨f,hf,tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      h,by simp⟩
  | succ a ih =>
    have hzero : f 0 = 0 := by
      have hz : Tendsto (fun t : ℝ => t^(a+1)) (𝓝[≠] (0:ℝ)) (𝓝 (0^(a+1))) :=
        ((tendsto_id (x := 𝓝 (0:ℝ))).pow (a+1)).mono_left nhdsWithin_le_nhds
      have hf' := hz.smul h
      rw [zero_pow (by omega : a+1 ≠ 0),zero_smul] at hf'
      apply tendsto_nhds_unique (show Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 (f 0)) from
        hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      apply hf'.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [smul_inv_smul₀ (pow_ne_zero (a+1) (show ε ≠ 0 from hε))]
    have hlim : Tendsto (fun ε => (ε^a)⁻¹ • dslope f 0 ε) (𝓝[≠] 0) (𝓝 v) := by
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simp [dslope_of_ne _ (show ε ≠ 0 from hε),slope,hzero,pow_succ,smul_smul,mul_comm]
    obtain ⟨g,hg,hg0,he⟩ := ih (analytic_dslope hf) hlim
    refine ⟨g,hg,hg0,fun ε => ?_⟩
    have hd := sub_smul_dslope f 0 ε
    rw [sub_zero,hzero,sub_zero,he,smul_smul,← pow_succ'] at hd
    exact hd.symm

/-- At each fixed input the analytic dependence on the operation
parameter gives an analytic remainder of the next order. -/
theorem analytic_expansion {p : ℝ → E} {v : E} (hp : AnalyticAt ℝ p 0)
    (h : Tendsto (fun ε => (ε^a)⁻¹ • (p ε - x)) (𝓝[≠] 0) (𝓝 v)) :
    ∃ R : ℝ → E, AnalyticAt ℝ R 0 ∧
      ∀ ε, p ε = x + ε^a • v + ε^(a+1) • R ε := by
  obtain ⟨g,hg,hg0,he⟩ := factor_limit (hp.sub analyticAt_const) h
  refine ⟨dslope g 0,analytic_dslope hg,fun ε => ?_⟩
  have hd := sub_smul_dslope g 0 ε
  rw [sub_zero,hg0] at hd
  rw [pow_succ,mul_smul,hd,smul_sub]
  have he' : p ε - x = ε^a • g ε := he ε
  rw [← he']
  abel

end Stability.Pulses
