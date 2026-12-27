import Mathlib

/-! Smooth division along the small parameter of a flow word. All
derivatives are joint in the initial state and the small parameter. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Set intervalIntegral MeasureTheory ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
theorem tube {G : E × ℝ → F} {x : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ G (x,t)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ Metric.closedBall x r ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ 1 G p := by
  let S := {p | ContDiffAt ℝ 1 G p}
  have hs : IsOpen S := isOpen_iff_mem_nhds.mpr (fun p hp =>
    (show ContDiffAt ℝ 1 G p from hp).eventually (by simp))
  obtain ⟨U,V,hU,_,hu,hv,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) (isCompact_Icc (a := (0:ℝ)) (b := 1)) hs
    (by rintro ⟨z,t⟩ ⟨hz,ht⟩; change z = x at hz; subst z; exact (h t ht).of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  obtain ⟨r,hr,hh⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hU.mem_nhds (hu (mem_singleton x)))
  exact ⟨r,hr,fun p hp => hsub ⟨hh hp.1,hv hp.2⟩⟩

def stateD (G : E × ℝ → F) (p : E × ℝ) :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inl ℝ E ℝ)

def avg (G : E × ℝ → F) (x : E) := ∫ t in (0:ℝ)..1, G (x,t)

omit [CompleteSpace F] in
theorem avg_deriv {G : E × ℝ → F} {x : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ G (x,t)) :
    ∃ s ∈ 𝓝 x, ∀ y ∈ s, HasFDerivAt (avg G) (avg (stateD G) y) y := by
  obtain ⟨r,hr,hh⟩ := tube h
  let S := Metric.closedBall x r ×ˢ Icc (0:ℝ) 1
  have hD (p) (hp : p ∈ S) : ContinuousAt (stateD G) p :=
    ((hh p hp).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  obtain ⟨K,hK⟩ := ((isCompact_closedBall x r).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
      (f := stateD G) (fun p hp => (hD p hp).continuousWithinAt)
  have hc {y} (hy : y ∈ Metric.ball x r) : ContinuousOn (fun t => G (y,t)) (Icc (0:ℝ) 1) :=
    fun t ht => ((hh (y,t) ⟨Metric.ball_subset_closedBall hy,ht⟩).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine ⟨Metric.ball x r,Metric.ball_mem_nhds _ hr,fun y hy => ?_⟩
  have hy' := Metric.isOpen_ball.mem_nhds hy
  have hd : ContinuousOn (fun t => stateD G (y,t)) (Icc (0:ℝ) 1) :=
    fun t ht => ((hD (y,t) ⟨Metric.ball_subset_closedBall hy,ht⟩).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z t => G (z,t)) (F' := fun z t => stateD G (z,t)) (bound := fun _ => K)
    hy' ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [hy'] with z hz
    rw [uIoc_of_le zero_le_one]
    exact ((hc hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]; exact hc hy
  · rw [uIoc_of_le zero_le_one]
    exact (hd.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact Eventually.of_forall fun t ht z hz =>
      hK (z,t) ⟨Metric.ball_subset_closedBall hz,Ioc_subset_Icc_self ht⟩
  · rw [uIoc_of_le zero_le_one]
    refine Eventually.of_forall fun t ht z hz => ?_
    have h₁ := (hh (z,t) ⟨Metric.ball_subset_closedBall hz,Ioc_subset_Icc_self ht⟩).differentiableAt
      one_ne_zero
    exact h₁.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk (hasFDerivAt_const t z))

theorem avg_smooth {G : E × ℝ → F} {x : E}
    (h : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ G (x,t)) :
    ContDiffAt ℝ ∞ (avg G) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing F with
  | zero =>
    obtain ⟨s,hs,hd⟩ := avg_deriv h
    exact contDiffAt_zero.mpr ⟨s,hs,fun y hy => (hd y hy).continuousAt.continuousWithinAt⟩
  | succ n ih =>
    exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_,avg_deriv h,ih
      (fun t ht => ((h t ht).fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_comp
        contDiffAt_const)⟩



def partialT (f : ℝ × E → F) (z : ℝ × E) := fderiv ℝ f z (1,0)

def blend (q : (ℝ × E) × ℝ) := (q.2 * q.1.1, q.1.2)

theorem divide_once {f : ℝ × E → F} (hf : ∀ x, ContDiffAt ℝ ∞ f (0,x))
    (hz : ∀ x, f (0,x) = 0) :
    ∃ u : ℝ × E → F, (∀ x, ContDiffAt ℝ ∞ u (0,x)) ∧ ∀ z, f z = z.1 • u z := by
  let g := avg (partialT f ∘ blend)
  let u (z : ℝ × E) := if z.1 = 0 then g z else z.1⁻¹ • f z
  refine ⟨u,fun x => ?_,?_⟩
  · have hg : ContDiffAt ℝ ∞ g (0,x) := by
      apply avg_smooth
      intro t ht
      have h₀ : ContDiffAt ℝ ∞ f (blend ((0,x),t)) := by simpa [blend] using hf x
      have h₁ : ContDiffAt ℝ ∞ (partialT f) (blend ((0,x),t)) :=
        (h₀.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffAt_const
      exact h₁.comp _ (by unfold blend; fun_prop)
    have hc : IsOpen {p | ContDiffAt ℝ 1 f p} :=
      isOpen_iff_mem_nhds.mpr (fun p hp => (show ContDiffAt ℝ 1 f p from hp).eventually (by simp))
    obtain ⟨U,V,hU,_,hu,hv,hsub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := ((0:ℝ),x))) (isCompact_Icc (a := (0:ℝ)) (b := 1))
      (hc.preimage (show Continuous (blend (E := E)) by unfold blend; fun_prop))
      (by
        rintro ⟨z,t⟩ ⟨hz',ht⟩
        change z = (0,x) at hz'
        subst z
        change ContDiffAt ℝ 1 f (blend ((0,x),t))
        simpa [blend] using (hf x).of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    apply hg.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds (hu (mem_singleton _))] with z hz'
    dsimp only [u]
    split
    · rfl
    next hne =>
      have hm (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ContDiffAt ℝ 1 f (blend (z,t)) := by
        rw [uIcc_of_le zero_le_one] at ht
        exact hsub ⟨hz',hv ht⟩
      have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
          HasDerivAt (fun s : ℝ => f (blend (z,s))) (z.1 • partialT f (blend (z,t))) t := by
        have h := ((hm t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          (((hasDerivAt_id' t).mul_const z.1).prodMk (hasDerivAt_const t z.2))
        rw [one_mul,show ((z.1,0):ℝ × E) = z.1 • ((1,0):ℝ × E) by ext <;> simp,map_smul] at h
        exact h
      have hi : ContinuousOn (fun s => z.1 • partialT f (blend (z,s))) (uIcc (0:ℝ) 1) := by
        intro t ht
        have hb : ContinuousAt (fun s => blend (z,s)) t := by unfold blend; fun_prop
        have hu : ContinuousAt (partialT f) (blend (z,t)) :=
          ((hm t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
        exact (continuousAt_const.smul (hu.comp (f := fun s => blend (z,s)) hb)).continuousWithinAt
      have he := integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable
      rw [intervalIntegral.integral_smul] at he
      change z.1 • g z = _ at he
      simp [blend,hz] at he
      rw [← he,inv_smul_smul₀ hne]
  · rintro ⟨s,x⟩
    by_cases h : s = 0
    · simp [h,hz]
    simp [u,h,smul_inv_smul₀]


theorem divide {f : ℝ × E → F} {v : E → F} {a : ℕ}
    (hf : ∀ x, ContDiffAt ℝ ∞ f (0,x))
    (h : ∀ x, Tendsto (fun ε => (ε^a)⁻¹ • f (ε,x)) (𝓝[≠] 0) (𝓝 (v x))) :
    ∃ u : ℝ × E → F, (∀ x, ContDiffAt ℝ ∞ u (0,x)) ∧ (∀ x, u (0,x) = v x) ∧
      ∀ z, f z = z.1^a • u z := by
  have hc (g : ℝ × E → F) (hg : ∀ x, ContDiffAt ℝ ∞ g (0,x)) (x : E) :
      Tendsto (fun ε => g (ε,x)) (𝓝[≠] 0) (𝓝 (g (0,x))) :=
    ((hg x).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left
      nhdsWithin_le_nhds
  induction a generalizing f with
  | zero =>
    simp only [pow_zero,inv_one,one_smul] at h
    exact ⟨f,hf,fun x => tendsto_nhds_unique (hc _ hf x) (h x),by simp⟩
  | succ a ih =>
    have hz (x : E) : f (0,x) = 0 := by
      have ht : Tendsto (fun t : ℝ => t^(a+1)) (𝓝[≠] (0:ℝ)) (𝓝 (0^(a+1))) :=
        ((tendsto_id (x := 𝓝 (0:ℝ))).pow (a+1)).mono_left nhdsWithin_le_nhds
      have hh := ht.smul (h x)
      rw [zero_pow (by omega : a+1 ≠ 0),zero_smul] at hh
      apply tendsto_nhds_unique (hc _ hf x)
      apply hh.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact smul_inv_smul₀ (pow_ne_zero _ (show ε ≠ 0 from hε)) _
    obtain ⟨g,hg,he⟩ := divide_once hf hz
    have hg' (x : E) : Tendsto (fun ε => (ε^a)⁻¹ • g (ε,x)) (𝓝[≠] 0) (𝓝 (v x)) := by
      apply (h x).congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hne : ε ≠ 0 := hε
      rw [he,pow_succ,smul_smul]
      dsimp
      rw [show (ε^a * ε)⁻¹ * ε = (ε^a)⁻¹ by field_simp]
    obtain ⟨u,hu,hu₀,hu'⟩ := ih hg hg'
    exact ⟨u,hu,hu₀,fun z => by rw [he,hu',pow_succ',mul_smul]⟩

end Stability.Pulses.Word
