import Stability.Section05.PeriodPicard

/-! # Variation of a fundamental matrix in a real parameter

The derivative of the transport is proved here, with no assumption on
mixed derivatives of solutions. A first-order candidate satisfies the
original differential equation up to a uniformly small residual.
Grönwall's bound converts this estimate to a derivative at the endpoint. -/
noncomputable section
namespace Stability.Period
open Picard Filter Topology Set

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]

def Parallel (A U : ℝ → E) :=
  U 0 = 1 ∧ ∀ t ∈ Picard.I, HasDerivAt U (A t * U t) t

theorem parallel_exists [CompleteSpace E] {A : ℝ → E} (ha : ContinuousOn A Picard.I) :
    ∃ U, Parallel A U := by
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hr : Regular (fun t x => A t * x) (max K 0) := by
    refine ⟨le_max_right _ _,fun y hy => ha.domRestrict.mul hy,?_⟩
    intro t ht x y
    rw [← mul_sub]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right
      ((hk t ht).trans (le_max_left K 0)) (norm_nonneg _))
  exact exists_solution hr 1

theorem Parallel.unique {A U V : ℝ → E} (h : Parallel A U) (g : Parallel A V)
    (ha : ContinuousOn A Picard.I) : EqOn U V Picard.I := by
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hd (t) (ht : t ∈ Picard.I) : HasDerivAt (U-V) (A t * (U-V) t) t := by
    rw [Pi.sub_apply,mul_sub]
    exact (h.2 _ ht).sub (g.2 _ ht)
  intro t ht
  exact sub_eq_zero.mp (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (HasDerivAt.continuousOn hd)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp [h.1,g.1]) (fun s hs => (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (hk _ (Ico_subset_Icc_self hs)) (norm_nonneg _))) t ht)

namespace Variation

variable {s : ℝ}

theorem tube {P : ℝ → ℝ → Prop} (h : ∀ t ∈ Picard.I, ∀ᶠ z : ℝ × ℝ in 𝓝 (s,t), P z.1 z.2) :
    ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, P r t := by
  let U := {z : ℝ × ℝ | P z.1 z.2}
  have hi : ({s} : Set ℝ) ×ˢ Picard.I ⊆ interior U := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    change u = s at hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨V,W,hv,_,hs,hw,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  filter_upwards [hv.mem_nhds (hs (mem_singleton s))] with r hr t ht
  change (r,t) ∈ U
  exact interior_subset (hh (show (r,t) ∈ V ×ˢ W from ⟨hr,hw ht⟩))

def Joint (A : ℝ → ℝ → E) (s : ℝ) :=
  ∀ t ∈ Picard.I, ContinuousAt (fun z : ℝ × ℝ => A z.1 z.2) (s,t)

omit [NormedAlgebra ℝ E] in
theorem Joint.time {A : ℝ → ℝ → E} (h : Joint A s) {t : ℝ} (ht : t ∈ Picard.I) :
    ContinuousAt (A s) t :=
  (h t ht).comp (continuousAt_const.prodMk_nhds continuousAt_id)

omit [NormedAlgebra ℝ E] in
theorem Joint.bound {A : ℝ → ℝ → E} (h : Joint A s) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, ‖A r t‖ ≤ K := by
  have ha : ContinuousOn (A s) Picard.I := fun t ht => (h.time ht).continuousWithinAt
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  refine ⟨max K 0 + 1,by positivity,tube ?_⟩
  intro t ht
  exact (h t ht).norm.eventually (ge_mem_nhds
    ((hk t ht).trans_lt ((le_max_left K 0).trans_lt (lt_add_one _))))

/-- A uniform first-order estimate on a compact range of times. -/
theorem uniform {R D : ℝ → ℝ → E} (hc : Joint D s)
    (hz : ∀ t ∈ Picard.I, R s t = 0 ∧ D s t = 0)
    (hd : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, HasDerivAt (fun u => R u t) (D r t) r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, ‖R r t‖ ≤ ε*‖r-s‖ := by
  have hb : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, ‖D r t‖ ≤ ε := by
    apply tube
    intro t ht
    exact (hc t ht).norm.eventually (ge_mem_nhds (by simpa [(hz t ht).2]))
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (hd.and hb)
  filter_upwards [Metric.ball_mem_nhds s hδ] with r hr t ht
  have h := (convex_ball s δ).norm_image_sub_le_of_norm_deriv_le
    (f := fun u => R u t) (fun u hu => ((hs hu).1 _ ht).differentiableAt)
    (fun u hu => by rw [((hs hu).1 _ ht).deriv]; exact (hs hu).2 _ ht)
    (Metric.mem_ball_self hδ) hr
  simpa only [(hz t ht).1,sub_zero] using h

variable {A D U : ℝ → ℝ → E} {V : ℝ → E}

theorem endpoint (ha : Joint A s) (hd : Joint D s)
    (hA : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, HasDerivAt (fun b => A b t) (D r t) r)
    (hu : ∀ᶠ r in 𝓝 s, Parallel (A r) (U r)) (hv : V 0 = 0)
    (hV : ∀ t ∈ Picard.I, HasDerivAt V (D s t * U s t + A s t * V t) t) :
    HasDerivAt (fun r => U r 1) (V 1) s := by
  let B := fun r t => U s t + (r-s) • V t
  let W := fun t => D s t * U s t + A s t * V t
  let R := fun r t => A r t * B r t - (A s t * U s t + (r-s) • W t)
  let dR := fun r t => D r t * B r t + A r t * V t - W t
  have hU := hu.self_of_nhds
  have hc : Joint dR s := by
    intro t ht
    have u := (hU.2 _ ht).continuousAt
    have v := (hV _ ht).continuousAt
    have w : ContinuousAt W t := ((hd.time ht).mul u).add ((ha.time ht).mul v)
    exact ((hd _ ht).mul ((show ContinuousAt (fun z : ℝ × ℝ => U s z.2) (s,t) from by fun_prop).add
      ((continuousAt_fst.sub continuousAt_const).smul (show ContinuousAt (fun z : ℝ × ℝ => V z.2) (s,t) from by fun_prop))) |>.add
        ((ha _ ht).mul (show ContinuousAt (fun z : ℝ × ℝ => V z.2) (s,t) from by fun_prop))).sub (show ContinuousAt (fun z : ℝ × ℝ => W z.2) (s,t) from by fun_prop)
  have hr : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, HasDerivAt (fun u => R u t) (dR r t) r := by
    filter_upwards [hA] with r h t ht
    have h₁ (a b : E) : HasDerivAt (fun z : ℝ => a + (z-s) • b) b r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).sub_const s).smul_const b).const_add a
    exact ((h _ ht).mul (h₁ _ _)).sub (h₁ _ _)
  obtain ⟨K,hK,hk⟩ := ha.bound
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let η := ε * K / (Real.exp K - 1)
  have he : 0 < Real.exp K - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hK)
  have hη : 0 < η := by unfold η; positivity
  have hb := uniform hc (fun t _ => by simp [R,dR,B,W]) hr hη
  filter_upwards [hb,hk,hu] with r h₁ h₂ h₃
  let Z := fun t => U r t - B r t
  have hz (t) (ht : t ∈ Picard.I) : HasDerivAt Z (A r t * Z t + R r t) t := by
    convert! (h₃.2 t ht).sub ((hU.2 t ht).add ((hV t ht).const_smul (r-s))) using 1
    simp only [Z,R,W,mul_sub]
    abel
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (K := K) (ε := η * ‖r-s‖) (δ := 0) (HasDerivAt.continuousOn hz)
    (fun t ht => (hz t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [Z,B,hv,hU.1,h₃.1])
    (fun t ht => (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (h₂ _ (Ico_subset_Icc_self ht)) (norm_nonneg _)))
      (h₁ _ (Ico_subset_Icc_self ht)))) 1 (right_mem_Icc.mpr zero_le_one)
  rw [sub_zero,gronwallBound_of_K_ne_0 hK.ne'] at hh
  rw [← sub_add_eq_sub_sub]
  apply hh.trans_eq
  simp only [η,zero_mul,zero_add,mul_one]
  field_simp

end Variation
end Stability.Period
