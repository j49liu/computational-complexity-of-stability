import Stability.Section04.AttractionConstruction

/-! Forward continuation in the coordinates of the polynomial decoder.
The clipping and gluing argument extends Plane.ScoreContinue to every
dimension, using the Euclidean radius as a stationary barrier. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Set Filter Topology Metric

variable {n : ℕ}

abbrev coord (x : Space n) := (sep n).symm x
def dot (x y : Space n) := ∑ i, coord x i * coord y i

theorem radius_sq (x : Space n) : radius x ^ 2 = ∑ i, coord x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem radius_zero : radius (0 : Space n) = 0 := by simp [radius]

theorem radius_cont : Continuous (radius (n := n)) := by
  unfold radius
  exact (continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp (sep n).symm.continuous).pow _)).sqrt

theorem norm_le_radius (x : Space n) : ‖x‖ ≤ radius x := by
  rw [← (sep n).symm.norm_map x]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun i => coord x i ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem radius_pos {x : Space n} (h : x ≠ 0) : 0 < radius x :=
  (norm_pos_iff.mpr h).trans_le (norm_le_radius x)

theorem coord_deriv {I : Set ℝ} {γ : ℝ → Space n} {t : ℝ} {v : Space n}
    (hd : HasDerivWithinAt γ v I t) (i : Fin (n+2)) :
    HasDerivWithinAt (fun s => coord (γ s) i) (coord v i) I t :=
  hasDerivWithinAt_pi.mp
    ((sep n).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
      t hd) i

theorem sq_deriv {I : Set ℝ} {γ : ℝ → Space n} {t : ℝ} {v : Space n}
    (hd : HasDerivWithinAt γ v I t) :
    HasDerivWithinAt (fun s => radius (γ s) ^ 2) (2 * dot (γ t) v) I t := by
  simp only [radius_sq,dot,Finset.mul_sum,← mul_assoc]
  apply HasDerivWithinAt.fun_sum
  intro i _
  simpa [mul_assoc] using (coord_deriv hd i).fun_pow 2

private def clip (R : ℝ) (z : Space n) :=
  sep n (fun i => max (-R) (min R (coord z i)))

private theorem clip_ball {R : ℝ} (hR : 0 ≤ R) (z : Space n) : clip R z ∈ closedBall 0 R := by
  rw [mem_closedBall,dist_zero_right,clip,LinearIsometryEquiv.norm_map,pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clip_eq {R : ℝ} {z : Space n} (hz : ‖z‖ ≤ R) : clip R z = z := by
  apply (sep n).symm.injective
  rw [clip,LinearIsometryEquiv.symm_apply_apply]
  funext i
  rw [← (sep n).symm.norm_map z] at hz
  have h := (norm_le_pi_norm (coord z) i).trans hz
  rw [Real.norm_eq_abs,abs_le] at h
  rw [min_eq_right h.2,max_eq_right h.1]

private theorem clip_nonexpanding (R : ℝ) (x y : Space n) :
    dist (clip R x) (clip R y) ≤ dist x y := by
  rw [clip,clip,(sep n).isometry.dist_eq,← (sep n).symm.isometry.dist_eq x y,
    dist_eq_norm,dist_eq_norm,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  refine le_trans ?_ (norm_le_pi_norm (coord x-coord y) i)
  rw [Pi.sub_apply,Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
  generalize coord x i = u
  generalize coord y i = v
  grind

private theorem clipped_curve {F : Space n → Space n} (h : LocallyLipschitz F)
    (z : Space n) {R T : ℝ} (hR : 0 ≤ R) (hT : 0 < T) :
    ∃ γ : ℝ → Space n, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => F ∘ clip R) (Icc 0 T) := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_closedBall (0 : Space n) R) h.locallyLipschitzOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space n) R).exists_bound_of_continuousOn
    h.continuous.continuousOn
  let L := Real.toNNReal B
  let a := Real.toNNReal ((L : ℝ)*T)
  have hp : IsPicardLindelof (fun _ => F ∘ clip R)
      (⟨0,left_mem_Icc.mpr hT.le⟩ : Icc (0:ℝ) T) z a 0 L K := by
    refine ⟨fun _ _ => ?_,fun _ _ => continuousOn_const,fun _ _ x _ => ?_,?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      exact (hK.dist_le_mul _ (clip_ball hR x) _ (clip_ball hR y)).trans
        (mul_le_mul_of_nonneg_left (clip_nonexpanding R x y) K.coe_nonneg)
    · exact (hB _ (clip_ball hR x)).trans (Real.le_coe_toNNReal _)
    · simp [a,hT.le,mul_nonneg L.coe_nonneg hT.le]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

variable {F : Space n → Space n} {z : Space n} {T : ℝ} {γ : ℝ → Space n}


def Inward (F : Space n → Space n) :=
  ∀ x, 1 ≤ radius x → dot x (F x) < 0

private theorem finite_curve (h : LocallyLipschitz F) (hs : Inward F) (z : Space n)
    (hT : 0 < T) : ∃ γ : ℝ → Space n, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => F) (Icc 0 T) := by
  let R := max 1 (radius z)
  have hr : 1 ≤ R := le_max_left _ _
  have hp := zero_le_one.trans hr
  obtain ⟨γ,hz,hγ⟩ := clipped_curve h z hp hT
  let f (t : ℝ) := radius (γ t) ^ 2
  let g (t : ℝ) := 2 * dot (γ t) (F (clip R (γ t)))
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (g t) (Icc 0 T) t :=
    sq_deriv (hγ t ht)
  have hi : f 0 ≤ R ^ 2 := by
    rw [show f 0 = radius z ^ 2 by simp [f,hz]]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
  have hf : ∀ ⦃t⦄, t ∈ Icc 0 T → f t ≤ R ^ 2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => R^2) (B' := fun _ => 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) hi (fun _ => hasDerivAt_const _ _) ?_
    intro t ht he
    have h₁ : R ≤ radius (γ t) := le_of_sq_le_sq he.ge (Real.sqrt_nonneg _)
    have h₂ : radius (γ t) ≤ R := le_of_sq_le_sq he.le hp
    unfold g
    rw [clip_eq ((norm_le_radius _).trans h₂)]
    exact mul_neg_of_pos_of_neg (by norm_num) (hs _ (hr.trans h₁))
  refine ⟨γ,hz,fun t ht => ?_⟩
  have hc := clip_eq ((norm_le_radius (γ t)).trans (le_of_sq_le_sq (hf ht) hp))
  simpa only [Function.comp_apply,hc] using hγ t ht

private theorem unique_arc {η : ℝ → Space n} (h : LocallyLipschitz F)
    (hγ : IsIntegralCurveOn γ (fun _ => F) (Icc 0 T))
    (hη : IsIntegralCurveOn η (fun _ => F) (Icc 0 T)) (h₀ : γ 0 = η 0) :
    EqOn γ η (Icc 0 T) := by
  let S := γ '' Icc 0 T ∪ η '' Icc 0 T
  have hS : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).union
      (isCompact_Icc.image_of_continuousOn hη.continuousOn)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    h.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F)
    (s := fun _ => S) (K := K) (fun _ _ => hK) hγ.continuousOn
    (fun t ht => (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inl ⟨t,Ico_subset_Icc_self ht,rfl⟩) hη.continuousOn
    (fun t ht => (hη t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht => Or.inr ⟨t,Ico_subset_Icc_self ht,rfl⟩) h₀

theorem forward (h : LocallyLipschitz F) (hs : Inward F) (z : Space n) :
    ∃ γ, ODE.Solves F z γ := by
  choose ψ h₀ hψ using fun t : ℝ =>
    finite_curve h hs z (show 0 < |t|+1 by positivity)
  let γ (t : ℝ) := ψ t t
  have heq (t u : ℝ) (hu : u ∈ Icc 0 (|t|+1)) : γ u = ψ t u := by
    have ht : u ≤ |u|+1 := by linarith [le_abs_self u]
    exact unique_arc h ((hψ u).mono (Icc_subset_Icc_right ht))
      ((hψ t).mono (Icc_subset_Icc_right hu.2)) ((h₀ u).trans (h₀ t).symm)
      (right_mem_Icc.mpr hu.1)
  refine ⟨γ,h₀ 0,fun t ht => ?_⟩
  have hI : t ∈ Ico 0 (|t|+1) := ⟨ht,by linarith [le_abs_self t]⟩
  have hn : Icc 0 (|t|+1) ∈ 𝓝[Ici 0] t := by
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hI.2)
  rw [heq t t (Ico_subset_Icc_self hI)]
  exact ((hψ t t (Ico_subset_Icc_self hI)).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem
    (Filter.mem_of_superset hn (fun u => heq t u)) ht


end Stability.Radial
