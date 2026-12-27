import Stability.Section02.Polynomial

/-! The compactness argument in Proposition 11.2. We use the solution
predicate on the whole positive half-line. Monotonicity of the energy
is deduced from the bound at every initial point. -/
noncomputable section
namespace Stability.Endpoint
open Plane Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {V : E → ℝ} {x y : E} {γ η : ℝ → E}

/-- The energy version of the growth promise with constant one. -/
def Bound (F : E → E) (V : E → ℝ) : Prop :=
  ∀ x, (∃ γ, ODE.Solves F x γ) ∧
    ∀ γ, ODE.Solves F x γ → ∀ t : ℝ, 0 ≤ t → V (γ t) ≤ V x

private theorem translate (hγ : ODE.Solves F x γ) {s : ℝ} (hs : 0 ≤ s) :
    ODE.Solves F (γ s) (fun t => γ (s+t)) := by
  refine ⟨by simp,fun t ht => ?_⟩
  have hm : MapsTo (fun u => s+u) (Ici 0) (Ici 0) :=
    fun _ hu => add_nonneg hs hu
  have hd : HasDerivWithinAt (fun u => s+u) 1 (Ici 0) t :=
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt
  simpa only [one_smul,Function.comp_def] using (hγ.2 _ (hm ht)).scomp t hd hm

theorem Bound.nonincreasing (hb : Bound F V) (hγ : ODE.Solves F x γ)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : V (γ t) ≤ V (γ s) := by
  simpa using (hb _).2 _ (translate hγ hs) _ (sub_nonneg.mpr hst)

omit [NormedSpace ℝ E] in
private theorem small (hv : Continuous V) (hz : V 0 = 0) {b : ℝ} (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ < δ → V x < b := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp
    ((hv.continuousAt (x := 0)).eventually (gt_mem_nhds (hz.trans_lt hb)))
  exact ⟨δ,hδ,fun x hx => h (by simpa using hx : x ∈ Metric.ball 0 δ)⟩

theorem Bound.stable (hb : Bound F V) (hv : Continuous V) (hz : V 0 = 0)
    (hd : ∀ x, ‖x‖ ^ 2 ≤ V x) : ODE.LS F := by
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := small hv hz (sq_pos_of_pos hε)
  exact ⟨δ,hδ,fun x hx => ⟨(hb x).1,fun γ hγ t ht =>
    lt_of_pow_lt_pow_left₀ 2 hε.le
      (((hd _).trans ((hb x).2 γ hγ t ht)).trans_lt (h x hx))⟩⟩

variable [ProperSpace E]

/-- A limit of points visited at arbitrarily late times starts a
solution with constant energy. -/
theorem Bound.constant_cluster (hb : Bound F V) (hf : LocallyLipschitz F)
    (hv : Continuous V) (hd : ∀ x, ‖x‖ ^ 2 ≤ V x)
    (hγ : ODE.Solves F x γ) :
    ∃ y η, ODE.Solves F y η ∧ (∀ t : ℝ, 0 ≤ t → V (η t) = V y) ∧
      V y ≤ V x ∧ Tendsto (V ∘ γ) atTop (𝓝 (V y)) := by
  let R := Real.sqrt (V x)
  let B := Metric.closedBall (0:E) R
  have hi (z : E) (h : V z ≤ V x) : z ∈ B := by
    rw [show B = _ from rfl,Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le ((hd z).trans h)
  have hc : IsCompact B := isCompact_closedBall _ _
  have hg (t : ℝ) (ht : 0 ≤ t) := (hb x).2 _ hγ t ht
  obtain ⟨y,_,φ,hφ,hy⟩ := hc.tendsto_subseq (x := fun n : ℕ => γ n)
    (fun n => hi _ (hg n (Nat.cast_nonneg n)))
  have ht : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hyx : V y ≤ V x := le_of_tendsto (hv.continuousAt.tendsto.comp hy)
    (.of_forall fun n => hg _ (Nat.cast_nonneg (φ n)))
  let f (t : ℝ) := V (γ (max 0 t))
  have hmono : Antitone f := fun _ _ hab =>
    hb.nonincreasing hγ (le_max_left _ _) (max_le_max le_rfl hab)
  have hlim : Tendsto (V ∘ γ) atTop (𝓝 (⨅ t, f t)) := by
    refine (tendsto_atTop_ciInf hmono ⟨0,?_⟩).congr' ?_
    · rintro _ ⟨t,rfl⟩
      exact (sq_nonneg _).trans (hd _)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [f,max_eq_right ht]
  have hl : Tendsto (V ∘ γ) atTop (𝓝 (V y)) := by
    have eq := tendsto_nhds_unique (hlim.comp ht) (hv.continuousAt.tendsto.comp hy)
    exact eq ▸ hlim
  obtain ⟨η,hη⟩ := (hb y).1
  refine ⟨y,η,hη,fun t hpos => ?_,hyx,hl⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  have bound (n : ℕ) : dist (γ (φ n + t)) (η t) ≤
      dist (γ (φ n)) y * Real.exp (K * (t - 0)) := by
    have hshift := translate hγ (Nat.cast_nonneg (α := ℝ) (φ n))
    refine dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
      (s := fun _ => B) (K := K) (a := 0) (b := t)
      (fun _ _ => hK)
      (hshift.2.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu => (hshift.2 _ hu.1).mono (Ici_subset_Ici.mpr hu.1))
      (fun u hu => hi _ (hg _ (add_nonneg (Nat.cast_nonneg _) hu.1)))
      (hη.2.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu => (hη.2 _ hu.1).mono (Ici_subset_Ici.mpr hu.1))
      (fun u hu => hi _ (((hb y).2 _ hη u hu.1).trans hyx)) ?_ t (right_mem_Icc.mpr hpos)
    simp [hη.1]
  have shifted : Tendsto (fun n => γ (φ n + t)) atTop (𝓝 (η t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) bound ?_
    simpa only [Function.comp_def,dist_self,zero_mul] using
      (hy.dist (tendsto_const_nhds (x := y))).mul_const (Real.exp (K * (t - 0)))
  exact tendsto_nhds_unique (hv.continuousAt.tendsto.comp shifted)
    (hl.comp (tendsto_atTop_mono (fun n => le_add_of_nonneg_right hpos) ht))

theorem Bound.criterion (hb : Bound F V) (hf : LocallyLipschitz F)
    (hv : Continuous V) (hz : V 0 = 0) (hd : ∀ x, ‖x‖ ^ 2 ≤ V x)
    {Z : E → Prop} (hzr : ∀ x γ, ODE.Solves F x γ →
      (Z x ↔ ∀ t : ℝ, 0 ≤ t → V (γ t) = V x)) :
    (ODE.LAS F ↔ ∃ b : ℝ, 0 < b ∧ ∀ x, V x < b → Z x → x = 0) ∧
    (ODE.GAS F ↔ ∀ x, Z x → x = 0) := by
  have hls := hb.stable hv hz hd
  have hzero (x : E) (hm : ODE.Basin F x) (hx : Z x) : x = 0 := by
    obtain ⟨γ,hγ,ht⟩ := hm
    have h : V 0 = V x := tendsto_nhds_unique (hv.continuousAt.tendsto.comp ht)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t h =>
        ((hzr _ _ hγ).mp hx t h).symm))
    rw [hz] at h
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x,hd x])
  have converge (x : E) (h : ∀ y, V y ≤ V x → Z y → y = 0) : ODE.Basin F x := by
    obtain ⟨γ,hγ⟩ := (hb x).1
    obtain ⟨y,η,hη,he,hyx,ht⟩ := hb.constant_cluster hf hv hd hγ
    have hh := h y hyx ((hzr _ _ hη).mpr he)
    rw [hh,hz] at ht
    refine ⟨γ,hγ,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t hlt
    rw [dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hd _).trans_lt hlt)
  refine ⟨⟨?_,?_⟩,⟨fun h x => hzero x (h.2 x),fun h =>
    ⟨hls,fun x => converge x (fun y _ => h y)⟩⟩⟩
  · rintro ⟨_,δ,hδ,ha⟩
    exact ⟨δ ^ 2,sq_pos_of_pos hδ,fun x hx =>
      hzero x (ha x (lt_of_pow_lt_pow_left₀ 2 hδ.le ((hd x).trans_lt hx)))⟩
  rintro ⟨b,hb',h⟩
  obtain ⟨δ,hδ,he⟩ := small hv hz hb'
  exact ⟨hls,δ,hδ,fun x hx => converge x (fun y hy => h y (hy.trans_lt (he _ hx)))⟩

end Stability.Endpoint
