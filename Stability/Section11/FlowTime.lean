import Stability.Section11.FlowGerm

/-! Extend the chosen solutions slightly through the initial time.
At positive times use a germ based a little earlier on the same orbit. -/
noncomputable section
namespace Stability.Average.Flow
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {F : E → E} {x : E} {γ : ℝ → E}

theorem positive (ha : ∀ z, AnalyticAt ℝ F z) (hl : LocallyLipschitz F)
    (hγ : ODE.Solves F x γ) {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ γ t := by
  obtain ⟨a⟩ := germ (ha (γ t))
  have hc : ContinuousAt γ t := hγ.2.continuousOn.continuousAt (Ici_mem_nhds ht)
  have hs : ∀ᶠ s in 𝓝 t, γ s ∈ a.U ∧ 0 < s ∧ t-a.δ < s :=
    (hc.tendsto.eventually (eventually_mem_set.mpr a.near)).and
      ((lt_mem_nhds ht).and (lt_mem_nhds (sub_lt_self _ a.pos)))
  obtain ⟨s,⟨hu,hp,hd⟩,hst⟩ :=
    ((hs.filter_mono (show 𝓝[<] t ≤ 𝓝 t from nhdsWithin_le_nhds)).and
       self_mem_nhdsWithin).exists
  change s < t at hst
  have h : AnalyticAt ℝ (fun r => (γ s,r-s)) t :=
    analyticAt_const.prod (analyticAt_id.sub analyticAt_const)
  apply ((a.analytic _ hu _ (a.in_time (sub_nonneg.mpr hst.le)
    (show t-s < a.δ by linarith))).comp_of_eq h rfl).congr
  filter_upwards [Ioo_mem_nhds hst (show t < s+a.δ by linarith)] with r hr
  change a.path (γ s,r-s) = γ r
  rw [a.matches_solution hl hu (forward_shift hγ hp.le) (by linarith [hr.1]) (by linarith [hr.2])]
  simp

theorem complete_path (ha : ∀ z, AnalyticAt ℝ F z) (hl : LocallyLipschitz F)
    (hγ : ODE.Solves F x γ) :
    ∃ v, ODE.Solves F x v ∧ AnalyticOnNhd ℝ v (Ici 0) := by
  obtain ⟨a⟩ := germ (ha x)
  let v := fun t => if 0 ≤ t then γ t else a.path (x,t)
  have he : EqOn v γ (Ici 0) := fun _ ht => ite_eq_left ht
  have hv : ODE.Solves F x v := by
    refine ⟨(he self_mem_Ici).trans hγ.1,fun t ht => ?_⟩
    rw [he ht]
    exact (hγ.2 _ ht).congr (fun _ hs => he hs) (he ht)
  refine ⟨v,hv,fun t ht => ?_⟩
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|ht'
  · have hi : AnalyticAt ℝ (fun r : ℝ => (x,r)) 0 := analyticAt_const.prod analyticAt_id
    apply ((a.analytic x a.initial 0 a.at_zero).comp_of_eq hi rfl).congr
    filter_upwards [gt_mem_nhds a.pos] with r hr
    change a.path (x,r) = v r
    unfold v
    split
    · exact a.matches_solution hl a.initial hγ (by assumption) hr
    rfl
  exact (positive ha hl hv ht')

end Stability.Average.Flow
