import Stability.Section11.PowerPreparation

/-! A nonzero analytic germ vanishing at the origin has a regular line.
Its complementary hyperplane will carry the coefficient tests. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

theorem direction (hf : AnalyticAt ℝ f 0) (h0 : f 0 = 0) (hne : ¬ f =ᶠ[𝓝 0] 0) :
    ∃ v : E, v ≠ 0 ∧ ¬ (fun t : ℝ => f (t • v)) =ᶠ[𝓝 0] 0 := by
  obtain ⟨ε,hε,ha⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  have hx : ∃ x, dist x 0 < ε ∧ f x ≠ 0 := by
    by_contra! h
    exact hne (Metric.eventually_nhds_iff.mpr ⟨ε,hε,h⟩)
  obtain ⟨v,hv,hv'⟩ := hx
  refine ⟨v,fun h => hv' (h ▸ h0),fun he => ?_⟩
  have hg : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v)) (Icc 0 1) := by
    intro t ht
    have hb : dist (t • v) 0 < ε := by
      rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by simpa using hv)
    exact (ha hb).fun_comp (f := fun s : ℝ => s • v) (x := t)
      (analyticAt_id.fun_smul analyticAt_const)
  have hz : AnalyticOnNhd ℝ (0 : ℝ → ℝ) (Icc 0 1) := fun _ _ => analyticAt_const
  have hh := hg.eqOn_of_preconnected_of_eventuallyEq hz isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) he (right_mem_Icc.mpr zero_le_one)
  exact hv' (by simpa using hh)

theorem functional {v : E} (hv : v ≠ 0) : ∃ l : E →L[ℝ] ℝ, l v = 1 := by
  have hn := norm_ne_zero_iff.mpr hv
  obtain ⟨g,_,he⟩ := exists_dual_vector ℝ v hn
  refine ⟨‖v‖⁻¹ • g,?_⟩
  rw [smul_apply,he,smul_eq_mul]
  exact inv_mul_cancel₀ hn

def hyperplane (l : E →L[ℝ] ℝ) := LinearMap.ker l.toLinearMap

theorem dimension_drop [FiniteDimensional ℝ E] {l : E →L[ℝ] ℝ} {v : E} (h : l v = 1) :
    Module.finrank ℝ (hyperplane l) < Module.finrank ℝ E := by
  apply Submodule.finrank_lt
  intro he
  have hv : v ∈ hyperplane l := by rw [he]; trivial
  exact one_ne_zero (h.symm.trans (show l v = 0 from hv))


end Stability.PowerBound
