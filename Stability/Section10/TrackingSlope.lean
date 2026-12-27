import Stability.Section10.Tracking

/-! # Tracking via the right slope of the pulled-back distance

Restart the reference flow at x(t) and compare solutions at a nearby
time u. The first-order difference is h(t). Transporting that difference
back to time zero uses only the spatial Lipschitz estimate. -/
noncomputable section
namespace Stability.Tracking
open Real Filter Set Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M r l : ℝ} {G : ℝ × E → E} {g : E → E} {x h : ℝ → E}

def pull (G : ℝ × E → E) (x : ℝ → E) (t : ℝ) := G (-t,x t)

theorem pull_local (hz : ∀ p, G (0,p) = p)
    (hg : ∀ s t p, G (s, G (t,p)) = G (s+t,p))
    (hs : ∀ s p q, dist (G (s,p)) (G (s,q)) ≤ exp (l*|s|) * dist p q)
    (hf : ∀ p, HasDerivAt (fun t => G (t,p)) (g p) 0)
    {t : ℝ} {v : E} (hx : HasDerivAt x (g (x t) + v) t) :
    ContinuousAt (pull G x) t ∧ ∀ p : E, ∀ c : ℝ, exp (l*|t|)*‖v‖ < c →
      ∃ᶠ u in 𝓝[>] t, slope (fun z => dist (pull G x z) p) t u < c := by
  let e := fun z => x z - G (z-t,x t)
  have e₀ : e t = 0 := by simp [e,hz]
  have hh : HasDerivAt (fun z => G (z,x t)) (g (x t)) (t-t) := by rw [sub_self]; exact hf _
  have he : HasDerivAt e v t := by
    simpa [e,Function.comp_def] using hx.fun_sub (hh.scomp (h := fun z => z-t) t
      ((hasDerivAt_id' t).sub_const t))
  have close (u : ℝ) : dist (pull G x u) (pull G x t) ≤ exp (l*|u|) * ‖e u‖ := by
    have h := hs (-u) (x u) (G (u-t,x t))
    rw [hg,show -u+(u-t) = -t by ring,abs_neg,dist_eq_norm (x u)] at h
    exact h
  have hc : ContinuousAt (fun z => exp (l * |z|)) t := by fun_prop
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hzero := hc.tendsto.mul he.continuousAt.norm.tendsto
    rw [e₀,norm_zero,mul_zero] at hzero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun u => dist_nonneg) close
  intro p c hlt
  have hslope : Tendsto (slope e t) (𝓝[>] t) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.mp he).mono_left (nhdsGT_le_nhdsNE _)
  have hd := (hc.continuousWithinAt (s := Ioi t)).tendsto.mul hslope.norm
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds hlt)] with u hu hb
  have hh : 0 < u-t := sub_pos.mpr hu
  apply lt_of_le_of_lt _ hb
  rw [slope_def_field,slope_def_module,e₀,sub_zero,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hh,← mul_assoc,mul_right_comm,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hh.le
  exact (sub_le_iff_le_add.mpr (dist_triangle _ _ _)).trans (close u)

end Stability.Tracking
