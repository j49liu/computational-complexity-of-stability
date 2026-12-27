import Mathlib

/-! Proposition 11.3, the time average of an energy along a forward
flow. The derivative along the orbit uses only the right derivative at
time zero. The identity theorem gives strict decrease under attraction. -/
noncomputable section
namespace Stability.Average
open Filter Set Topology intervalIntegral

/-- The boundary terms of the translated integral. -/
theorem slide {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..1, g (s+t)) (g 1 - g 0) 0 := by
  let H (u : ℝ) := ∫ t in (0:ℝ)..u, g t
  have hd (u : ℝ) : HasDerivAt H (g u) u :=
    integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have he : (fun s => ∫ t in (0:ℝ)..1, g (s+t)) = fun s => H (s+1) - H s := by
    funext s
    unfold H
    rw [integral_comp_add_left,add_zero,eq_sub_iff_add_eq,add_comm]
    exact integral_add_adjacent_intervals (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)
  rw [he]
  have h := (hd (0+1)).comp 0 ((hasDerivAt_id' (0:ℝ)).add_const 1)
  simpa only [Function.comp_def,mul_one,zero_add] using! h.sub (hd 0)

/-- A monotone analytic energy cannot have a plateau of positive
length on a trajectory attracted to zero. -/
theorem strict_drop {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Ici 0))
    (hm : AntitoneOn g (Ici 0)) (hpos : 0 < g 0)
    (ht : Tendsto g atTop (𝓝 0)) : g 1 < g 0 := by
  by_contra! he
  have hloc : g =ᶠ[𝓝 (1/2:ℝ)] fun _ => g 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)]
      with t ht'
    exact (hm (self_mem_Ici) ht'.1.le ht'.1.le).antisymm
      (he.trans (hm ht'.1.le (show (0:ℝ) ≤ 1 from zero_le_one) ht'.2.le))
  have hconstant := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_Ici (by norm_num : (1/2:ℝ) ∈ Ici 0) hloc
  have ht' : Tendsto g atTop (𝓝 (g 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    exact (hconstant ht').symm
  exact hpos.ne (tendsto_nhds_unique ht ht')

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Φ : E → ℝ → E} {V : E → ℝ} {x v : E} {D : E →L[ℝ] ℝ}

def energy (Φ : E → ℝ → E) (V : E → ℝ) (x : E) := ∫ t in (0:ℝ)..1, V (Φ x t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem orbit_derivative (hg : ContinuousOn (V ∘ Φ x) (Ici 0))
    (hflow : ∀ s t, 0 ≤ s → 0 ≤ t → Φ (Φ x s) t = Φ x (s+t)) :
    HasDerivWithinAt (energy Φ V ∘ Φ x) (V (Φ x 1) - V (Φ x 0)) (Ici 0) 0 := by
  let g (t : ℝ) := V (Φ x (max 0 t))
  have hc : Continuous g :=
    hg.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left (0:ℝ) t)
  have he (s : ℝ) (hs : 0 ≤ s) :
      energy Φ V (Φ x s) = ∫ t in (0:ℝ)..1, g (s+t) := by
    apply integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    dsimp only [g]
    rw [hflow s t hs ht.1,max_eq_right (add_nonneg hs ht.1)]
  have hd := (slide hc).hasDerivWithinAt (s := Ici (0:ℝ))
  have hf := hd.congr (f₁ := energy Φ V ∘ Φ x) he (he 0 le_rfl)
  simpa [g] using hf

theorem orbital_identity (h0 : Φ x 0 = x)
    (hg : ContinuousOn (V ∘ Φ x) (Ici 0))
    (hflow : ∀ s t, 0 ≤ s → 0 ≤ t → Φ (Φ x s) t = Φ x (s+t))
    (hx : HasDerivWithinAt (Φ x) v (Ici 0) 0)
    (hD : HasFDerivAt (energy Φ V) D x) :
    D v = V (Φ x 1) - V x := by
  have hD' : HasFDerivAt (energy Φ V) D (Φ x 0) := h0.symm ▸ hD
  have h := (hD'.comp_hasDerivWithinAt 0 hx).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hh := (orbit_derivative hg hflow).derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [h0] at hh
  exact h.symm.trans hh

theorem strict_average (h0 : Φ x 0 = x)
    (hg : AnalyticOnNhd ℝ (V ∘ Φ x) (Ici 0))
    (hm : AntitoneOn (V ∘ Φ x) (Ici 0))
    (hflow : ∀ s t, 0 ≤ s → 0 ≤ t → Φ (Φ x s) t = Φ x (s+t))
    (hx : HasDerivWithinAt (Φ x) v (Ici 0) 0)
    (hD : HasFDerivAt (energy Φ V) D x)
    (hv : ContinuousAt V 0) (hz : V 0 = 0) (hp : 0 < V x) (hn : ∀ y, 0 ≤ V y)
    (ht : Tendsto (Φ x) atTop (𝓝 0)) :
    0 < energy Φ V x ∧ D v < 0 := by
  have hp' : 0 < (V ∘ Φ x) 0 := by simpa [h0]
  refine ⟨integral_pos zero_lt_one (hg.continuousOn.mono Icc_subset_Ici_self)
    (fun t _ => hn _) ⟨0,left_mem_Icc.mpr zero_le_one,hp'⟩,?_⟩
  rw [orbital_identity h0 hg.continuousOn hflow hx hD,sub_neg]
  have ht' := hv.tendsto.comp ht
  rw [hz] at ht'
  simpa only [Function.comp_apply,h0] using strict_drop hg hm hp' ht'

end Stability.Average
