import Stability.Section07.Retrace
import Stability.Section06.PeriodCutoff

/-! # Removing the signed clock from the chart

On a bounded network we extend the unweighted field to a globally
Lipschitz field. Both halves of its time axis are needed, since the
signed clock can run below its initial value. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Transport

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem compact_flow {G : E → E} (hc : ContDiff ℝ 1 G) (hs : HasCompactSupport G)
    (x : E) : ∃ v : ℝ → E, v 0 = x ∧ ∀ t, HasDerivAt v (G (v t)) t := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc.continuous
  let L := Real.toNNReal M
  have loc (T : ℝ) (hT : 0 < T) :
      ∃ v : ℝ → E, v 0 = x ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt v (G (v t)) t := by
    have hh : IsPicardLindelof (fun _ => G)
        (⟨0,neg_nonpos.mpr hT.le,hT.le⟩ : Icc (-T) T) x
        (Real.toNNReal (L*T)) 0 L K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ y _ => (hM y).trans (Real.le_coe_toNNReal M),?_⟩
      simp [mul_nonneg L.coe_nonneg hT.le]
    obtain ⟨v,hv,hd⟩ := hh.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨v,hv,fun t ht => (hd _ (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using fun t : ℝ => loc (|t|+1) (by positivity)
  let v (t : ℝ) := u t t
  have hmem (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
    ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have eq (t s : ℝ) (hs : s ∈ Ioo (-(|t|+1)) (|t|+1)) : v s = u t s := by
    let w := min (|t|+1) (|s|+1)
    have hw : 0 < w := by unfold w; positivity
    have h₁ : Ioo (-w) w ⊆ Ioo (-(|s|+1)) (|s|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have h₂ : Ioo (-w) w ⊆ Ioo (-(|t|+1)) (|t|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have h₀ : (0:ℝ) ∈ Ioo (-w) w := ⟨neg_lt_zero.mpr hw,hw⟩
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ => G) (s := fun _ => univ)
      (fun _ _ => hK.lipschitzOnWith) h₀
      (fun _ h => ⟨hd s _ (h₁ h),mem_univ _⟩)
      (fun _ h => ⟨hd t _ (h₂ h),mem_univ _⟩) ((hu s).trans (hu t).symm)
    rw [show -w = max (-(|t|+1)) (-(|s|+1)) by unfold w; grind]
    exact ⟨max_lt hs.1 (hmem s).1,lt_min hs.2 (hmem s).2⟩
  refine ⟨v,hu 0,fun t => ?_⟩
  exact (hd t t (hmem t)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem (hmem t)).mono (eq t))

open MeasureTheory intervalIntegral

theorem straighten {N : Set U} (hn : Bornology.IsBounded N)
    {G : U → U} {g : U → ℝ} (hG : ContDiff ℝ 1 G) (hg : Continuous g)
    {u : ℝ → U} {σ d φ : ℝ → ℝ} (hu : ContinuousOn u (Ici 0))
    (hσ : ContinuousOn σ (Ici 0)) (hd : ContinuousOn d (Ici 0))
    (hf : ContinuousOn φ (Ici 0)) (hz : σ 0 = 0) (hm : ∀ t, 0 ≤ t → u t ∈ N)
    (hσ' : ∀ t, 0 < t → HasDerivAt σ (d t) t)
    (hu' : ∀ t, 0 < t → HasDerivAt u (d t • G (u t)) t)
    (hf' : ∀ t, 0 < t → HasDerivAt φ (d t * g (u t)) t) :
    ∃ (v : ℝ → U) (θ : ℝ → ℝ), Continuous v ∧
      (∀ s, v s ∈ N → HasDerivAt v (G (v s)) s) ∧
      (∀ s, HasDerivAt θ (g (v s)) s) ∧
      EqOn u (v ∘ σ) (Ici 0) ∧ EqOn φ (θ ∘ σ) (Ici 0) := by
  obtain ⟨b,hb,hc,he⟩ := Period.Routing.cutoff hn.isCompact_closure
    (f := fun _ => (1:ℝ)) (fun _ _ => contDiffAt_const)
  let F := b • G
  have hF : ContDiff ℝ 1 F := hb.smul hG
  have hi (x) (hx : x ∈ N) : F x = G x := by
    have h : 1 = b x := (he x (subset_closure hx)).self_of_nhds
    exact (congrArg (fun c : ℝ => c • G x) h.symm).trans (one_smul _ _)
  obtain ⟨v,h₀,hv⟩ := compact_flow hF hc.smul_right (u 0)
  have hv' : Continuous v := continuous_iff_continuousAt.mpr fun s => (hv s).continuousAt
  have h₁ : EqOn u (v ∘ σ) (Ici 0) := by
    apply Inspection.unique hF hd hu (hv'.comp_continuousOn hσ) _ _ (by simp [hz,h₀])
    · intro t ht
      rw [hi _ (hm _ ht.le)]
      exact hu' _ ht
    exact fun t ht => (hv _).scomp t (hσ' t ht)
  let θ (s : ℝ) := φ 0 + ∫ r in (0:ℝ)..s, g (v r)
  have hv₂ : Continuous (fun r => g (v r)) := hg.comp hv'
  have hθ (s : ℝ) : HasDerivAt θ (g (v s)) s :=
    (integral_hasDerivAt_right (hv₂.intervalIntegrable _ _)
      (hv₂.stronglyMeasurableAtFilter _ _) hv₂.continuousAt).const_add _
  have hθ' : Continuous θ := continuous_iff_continuousAt.mpr fun s => (hθ s).continuousAt
  refine ⟨v,θ,hv',fun s h => hi _ h ▸ hv s,hθ,h₁,fun t ht => ?_⟩
  have hs := same (f := fun r => φ r - θ (σ r))
    (hf.sub (hθ'.comp_continuousOn hσ)) (fun r hr => by
      have H := hf' r hr
      rw [h₁ hr.le] at H
      simpa [Function.comp_def,smul_eq_mul] using! H.fun_sub ((hθ _).scomp r (hσ' r hr))) ht
  simpa [hz,θ,sub_eq_zero] using hs

end Transport
end Stability.Radial.Lift
