import Stability.Section05.PeriodPicard

/-! # Smooth dependence in the uniform norm

Restrict a jointly C¹ family to continuous paths on the unit interval.
The derivative in the parameter is uniform in time by compactness and
the mean value estimate. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Undo
open Set Filter Topology Picard

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E}

omit [NormedSpace ℝ E] in
theorem tube {P : E → ℝ → Prop}
    (h : ∀ t ∈ I, ∀ᶠ z : E × ℝ in 𝓝 (x,t), P z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ I, P y t := by
  let U := {z : E × ℝ | P z.1 z.2}
  have hi : ({x} : Set E) ×ˢ I ⊆ interior U := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    change u = x at hu
    subst u
    exact mem_interior_iff_mem_nhds.mpr (h t ht)
  obtain ⟨V,W,hv,_,hs,hw,hh⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hi
  filter_upwards [hv.mem_nhds (hs (mem_singleton x))] with y hy t ht
  change (y,t) ∈ U
  exact interior_subset (hh (show (y,t) ∈ V ×ˢ W from ⟨hy,hw ht⟩))

def path (f : ℝ → F) : C(I,F) := by
  classical
  exact if h : ContinuousOn f I then ⟨I.domRestrict f,h.domRestrict⟩ else 0

omit [NormedSpace ℝ F] in
theorem path_apply {f : ℝ → F} (hf : ContinuousOn f I) (t : I) : path f t = f t := by
  simp [path,hf]

def action (d : C(I,E →L[ℝ] F)) : E →L[ℝ] C(I,F) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun t => d t v,d.continuous.clm_apply continuous_const⟩
      map_add' := by intro u v; ext t; simp
      map_smul' := by intro r u; ext t; simp } ‖d‖ (by
    intro v
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    exact (d t).le_of_opNorm_le (d.norm_coe_le_norm t) v)

def partialD (A : E × ℝ → F) (x : E) (t : ℝ) :=
  (fderiv ℝ A (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)

variable {A : E × ℝ → F}

def Good (A : E × ℝ → F) (x : E) := ∀ t ∈ I, ContDiffAt ℝ 1 A (x,t)

theorem Good.near (h : Good A x) : ∀ᶠ y in 𝓝 x, Good A y :=
  tube fun t ht => (h t ht).eventually (by simp)

theorem Good.cont (h : Good A x) : ContinuousOn (fun t => A (x,t)) I :=
  fun t ht => ((h t ht).continuousAt.comp (f:=fun t => (x,t))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem Good.diff (h : Good A x) (t : ℝ) (ht : t ∈ I) :
    HasFDerivAt (fun y => A (y,t)) (partialD A x t) x :=
  ((h t ht).differentiableAt one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)

theorem Good.dcont (h : Good A x) (t : ℝ) (ht : t ∈ I) :
    ContinuousAt (fun z : E × ℝ => partialD A z.1 z.2) (x,t) :=
  ((h t ht).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const

theorem Good.time (h : Good A x) : ContinuousOn (partialD A x) I :=
  fun t ht => ((h.dcont t ht).comp (f:=fun t => (x,t))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem Good.uniform (h : Good A x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ I, ‖partialD A y t - partialD A x t‖ ≤ ε := by
  apply tube
  intro t ht
  have hh := h.dcont t ht
  have hc : ContinuousAt (fun z : E × ℝ => partialD A x z.2) (x,t) :=
    hh.comp (x:=(x,t)) (f:=fun z : E × ℝ => (x,z.2)) (continuousAt_const.prodMk_nhds continuousAt_snd)
  exact (hh.sub hc).norm.eventually (ge_mem_nhds (by simpa))

def pathD (A : E × ℝ → F) (x : E) := action (path (partialD A x))

theorem Good.apply (h : Good A x) (v : E) (t : I) : pathD A x v t = partialD A x t v := by
  change path (partialD A x) t v = _
  rw [path_apply h.time]

theorem Good.deriv (h : Good A x) :
    HasFDerivAt (fun y => path fun t => A (y,t)) (pathD A x) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := Metric.eventually_nhds_iff.mp (h.near.and (h.uniform he))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,path_apply (hs hy).1.cont,
    path_apply h.cont,h.apply]
  exact (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hs hz).1.diff t t.property).hasFDerivWithinAt)
    (fun z hz => (hs hz).2 t t.property) (Metric.mem_ball_self hδ) hy

theorem Good.deriv_cont (h : Good A x) : ContinuousAt (pathD A) x := by
  refine (Metric.continuousAt_iff' (f:=pathD A) (b:=x)).mpr ?_
  intro ε he
  filter_upwards [h.near,h.uniform (half_pos he)] with y hy hh
  rw [dist_eq_norm (pathD A y) (pathD A x)]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos he).le fun v => ?_
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  rw [sub_apply,ContinuousMap.sub_apply,hy.apply,h.apply]
  exact (partialD A y t - partialD A x t).le_of_opNorm_le (hh t t.property) v

theorem Good.smooth (h : Good A x) :
    ContDiffAt ℝ 1 (fun y => path fun t => A (y,t)) x :=
  contDiffAt_one_iff.mpr ⟨pathD A,{y | Good A y},h.near,
    fun _ hy => (Good.deriv_cont hy).continuousWithinAt,fun _ hy => Good.deriv hy⟩

end Stability.Period.Routing.Chart.Undo
