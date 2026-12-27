import Stability.Section10.LocalLift
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! ## Global attraction in Theorem 10.1

A bounded forward trajectory with one accumulation point in the basin
converges to the stable origin. In centered coordinates the diagonal
equations put every accumulation point on the invariant graph. -/
noncomputable section
namespace Stability.Tracking
open Plane Set Filter Topology Real

section Cluster

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → X} {γ η : ℝ → X} {x y : X}

private theorem translated (h : ODE.Solves F x γ) {s : ℝ} (hs : 0 ≤ s) :
    ODE.Solves F (γ s) (fun t => γ (s+t)) := by
  refine ⟨by simp,fun t ht => ?_⟩
  have hm : MapsTo (fun u => s+u) (Ici 0) (Ici 0) :=
    fun _ hu => add_nonneg hs hu
  have hd : HasDerivWithinAt (fun u => s+u) 1 (Ici 0) t :=
    ((hasDerivAt_id' t).const_add s).hasDerivWithinAt
  simpa only [one_smul,Function.comp_def] using (h.2 _ (hm ht)).scomp t hd hm

variable [ProperSpace X]

/-- For each fixed positive time, convergence of the initial points
along a sequence implies convergence of their translates. -/
theorem cluster_trajectory (hf : LocallyLipschitz F) (hγ : ODE.Solves F x γ)
    (hη : ODE.Solves F y η) {R : ℝ} (hb : ∀ t, 0 ≤ t → ‖γ t‖ ≤ R)
    {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hy : Tendsto (γ ∘ s) atTop (𝓝 y))
    {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun n => γ (s n+t)) atTop (𝓝 (η t)) := by
  let B := Metric.closedBall (0:X) R ∪ η '' Icc 0 t
  have hc : IsCompact B := (isCompact_closedBall _ _).union
    (isCompact_Icc.image_of_continuousOn (hη.2.continuousOn.mono Icc_subset_Ici_self))
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitzOn
  have bound (n : ℕ) : dist (γ (s n + t)) (η t) ≤
      dist (γ (s n)) y * Real.exp (K * (t - 0)) := by
    have hshift := translated hγ (hs n)
    refine dist_le_of_trajectories_ODE_of_mem (v := fun _ => F)
      (s := fun _ => B) (K := K) (a := 0) (b := t)
      (fun _ _ => hK)
      (hshift.2.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu => (hshift.2 _ hu.1).mono (Ici_subset_Ici.mpr hu.1))
      (fun u hu => Or.inl ?_)
      (hη.2.continuousOn.mono Icc_subset_Ici_self)
      (fun u hu => (hη.2 _ hu.1).mono (Ici_subset_Ici.mpr hu.1))
      (fun u hu => Or.inr ⟨u,Ico_subset_Icc_self hu,rfl⟩) ?_ t (right_mem_Icc.mpr ht)
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact hb _ (add_nonneg (hs n) hu.1)
    simp [hη.1]
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) bound ?_
  simpa only [Function.comp_def,dist_self,zero_mul] using
    (hy.dist (tendsto_const_nhds (x := y))).mul_const (Real.exp (K * (t - 0)))

theorem convergence_of_cluster (hf : LocallyLipschitz F) (hl : ODE.LS F)
    (hγ : ODE.Solves F x γ) {R : ℝ} (hb : ∀ t, 0 ≤ t → ‖γ t‖ ≤ R)
    {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hy : Tendsto (γ ∘ s) atTop (𝓝 y))
    (ha : ODE.Basin F y) : Tendsto γ atTop (𝓝 0) := by
  obtain ⟨η,hη,hη'⟩ := ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hl ε hε
  obtain ⟨t,ht,hδ'⟩ := ((eventually_ge_atTop 0).and
    (hη'.eventually (Metric.ball_mem_nhds _ hδ))).exists
  obtain ⟨n,hn⟩ := ((cluster_trajectory hf hγ hη hb hs hy ht).eventually
    (Metric.isOpen_ball.mem_nhds hδ')).exists
  have hu : 0 ≤ s n + t := add_nonneg (hs n) ht
  have hv := (he _ (show ‖γ (s n+t)‖ < δ by simpa using hn)).2 _ (translated hγ hu)
  filter_upwards [eventually_ge_atTop (s n + t)] with u hu'
  simpa using hv _ (sub_nonneg.mpr hu')

/-- It suffices that each orbit has a bounded forward solution and
all its limits at infinity lie in the basin. -/
theorem gas_of_clusters (hf : LocallyLipschitz F) (hl : ODE.LS F)
    (h : ∀ x, ∃ γ R, ODE.Solves F x γ ∧ (∀ t, 0 ≤ t → ‖γ t‖ ≤ R) ∧
      ∀ (s : ℕ → ℝ) y, Tendsto s atTop atTop → Tendsto (γ ∘ s) atTop (𝓝 y) →
        ODE.Basin F y) : ODE.GAS F := by
  refine ⟨hl,fun x => ?_⟩
  obtain ⟨γ,R,hγ,hb,hc⟩ := h x
  obtain ⟨y,_,φ,hφ,hy⟩ := (isCompact_closedBall (0:X) R).tendsto_subseq
    (x := fun n : ℕ => γ n) (fun n => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hb n (Nat.cast_nonneg _))
  let s (n : ℕ) := (φ n : ℝ)
  have ht : Tendsto s atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  exact ⟨γ,hγ,convergence_of_cluster (s := s) hf hl hγ hb (fun _ => Nat.cast_nonneg _) hy
    (hc s y ht hy)⟩

end Cluster


section Centered

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {f : E → E} {F : E × (ι → ℝ) → E × (ι → ℝ)} {d : ι → ℝ}

/-- In centered coordinates the graph is C = 0. The rates d i
are the orders of the retained moments in Theorem 10.1. -/
structure Centered (f : E → E) (F : E × (ι → ℝ) → E × (ι → ℝ)) (d : ι → ℝ) : Prop where
  graph : ∀ x, F (x,0) = (f x,0)
  diagonal : ∀ z i, (F z).2 i = -d i * z.2 i
  positive : ∀ i, 0 < d i

namespace Centered
variable (h : Centered f F d) {x : E × (ι → ℝ)} {γ : ℝ → E × (ι → ℝ)}
include h

theorem coordinates (hγ : ODE.Solves F x γ) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    (γ t).2 i = exp (-d i*t) * x.2 i := by
  let c := -d i
  have ha : ODE.Solves (fun y => c*y) (x.2 i) (fun t => (γ t).2 i) := by
    refine ⟨by simp [hγ.1],fun s hs => ?_⟩
    have hd := hasDerivWithinAt_pi.mp (hγ.2 s hs).snd i
    rw [h.diagonal] at hd
    exact hd
  have hb : ODE.Solves (fun y => c*y) (x.2 i) (fun s => exp (c*s) * x.2 i) := by
    refine ⟨by simp,fun s _ => ?_⟩
    have he := ((hasDerivAt_id' s).const_mul c).exp.mul_const (x.2 i)
    simpa only [mul_one,mul_comm (Real.exp _),mul_assoc] using he.hasDerivWithinAt (s := Ici 0)
  have hl : ContDiff ℝ 1 (fun y : ℝ => c * y) := contDiff_const.mul contDiff_id
  exact ha.unique hb hl.locallyLipschitz ht

theorem decay (hγ : ODE.Solves F x γ) :
    Tendsto (fun t => (γ t).2) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  apply (exp_decay (x.2 i) (h.positive i)).congr'
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [h.coordinates hγ i ht,mul_comm]

theorem restrict (x : E) (γ : ℝ → E × (ι → ℝ)) (hγ : ODE.Solves F (x,0) γ) :
    ODE.Solves f x (fun t => (γ t).1) := by
  refine ⟨by simp [hγ.1],fun t ht => ?_⟩
  have hz : (γ t).2 = 0 := by
    funext i
    simp [h.coordinates hγ i ht]
  have he : F (γ t) = (f (γ t).1,0) := by
    simpa only [← hz, Prod.mk.eta] using h.graph (γ t).1
  have hd : HasDerivWithinAt (fun u => (γ u).1) (F (γ t)).1 (Ici 0) t := (hγ.2 t ht).fst
  rw [he] at hd
  exact hd

theorem graph_basin (hf : ODE.GAS f) (x : E) : ODE.Basin F (x,0) := by
  obtain ⟨η,hη,ht⟩ := hf.2 x
  refine ⟨fun t => (η t,0),⟨by simp [hη.1],fun t hs => ?_⟩,
    ht.prodMk_nhds tendsto_const_nhds⟩
  change HasDerivWithinAt (fun t => (η t,0)) (F (η t,0)) (Ici 0) t
  rw [h.graph]
  exact (hη.2 t hs).prodMk (hasDerivWithinAt_const _ _ _)

variable [ProperSpace E]

theorem gas (hl : LocallyLipschitz F) (hs : ODE.LS F)
    (hb : ∀ x, ∃ γ R, ODE.Solves F x γ ∧ ∀ t, 0 ≤ t → ‖γ t‖ ≤ R)
    (hf : ODE.GAS f) : ODE.GAS F := by
  apply gas_of_clusters hl hs
  intro x
  obtain ⟨γ,R,hγ,hb⟩ := hb x
  refine ⟨γ,R,hγ,hb,fun s y ht hy => ?_⟩
  have hz : y.2 = 0 := tendsto_nhds_unique hy.snd_nhds ((h.decay hγ).comp ht)
  suffices y = (y.1,0) by rw [this]; exact h.graph_basin hf _
  exact Prod.ext rfl hz

theorem gas_iff (A : Cutoff f F) (hl : LocallyLipschitz f)
    (hb : ∀ x, ∃ γ R, ODE.Solves F x γ ∧ ∀ t, 0 ≤ t → ‖γ t‖ ≤ R) :
    ODE.GAS F ↔ ODE.GAS f :=
  ⟨(restriction h.restrict hl).2.2,fun hf => h.gas A.lip (A.ls hf.1) hb hf⟩

end Centered
end Centered
end Stability.Tracking

namespace Stability.Tracking.Centered
open Plane Set Real

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {f : E → E} {F : E × (ι → ℝ) → E × (ι → ℝ)} {d : ι → ℝ}
    (h : Centered f F d)

include h in
/-- An inward radial derivative on large spheres for bounded centered
variables traps every bounded set of initial conditions uniformly. -/
theorem bounded (hin : ∀ M : ℝ, 0 ≤ M → ∃ R : ℝ, ∀ z,
    ‖z.2‖ ≤ M → R ≤ ‖z.1‖ → inner ℝ z.1 (F z).1 < 0) (M : ℝ) (hM : 0 ≤ M) :
    ∃ L : ℝ, ∀ x γ, ‖x‖ ≤ M → ODE.Solves F x γ → ∀ t, 0 ≤ t → ‖γ t‖ ≤ L := by
  obtain ⟨R,hR⟩ := hin M hM
  let L := max R M
  have hm : M ≤ L := le_max_right _ _
  have hp := hM.trans hm
  refine ⟨L,fun x γ hx hg t ht => ?_⟩
  have he (u : ℝ) (hu : 0 ≤ u) : ‖(γ u).2‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg hM).mpr
    intro i
    rw [h.coordinates hg i hu,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    have h₁ : exp (-d i*u) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.positive i).le) hu)
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
      ((norm_le_pi_norm x.2 i).trans ((norm_snd_le x).trans hx))
  rw [Prod.norm_def]
  refine max_le (le_of_sq_le_sq ?_ hp) ((he t ht).trans hm)
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun s => ‖(γ s).1‖^2) (2 * inner ℝ (γ u).1 (F (γ u)).1) (Ici 0) u :=
    (show HasDerivWithinAt (fun s => (γ s).1) (F (γ u)).1 (Ici 0) u from (hg.2 u hu).fst).norm_sq
  have hi : ‖(γ 0).1‖^2 ≤ L^2 := by
    rw [hg.1]
    exact pow_le_pow_left₀ (norm_nonneg _) (((norm_fst_le x).trans hx).trans hm) _
  refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => L^2) (B' := fun _ => 0)
    (a := 0) (b := t) (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1))
    hi (fun _ => hasDerivAt_const _ _) ?_ (right_mem_Icc.mpr ht)
  intro u hu hy
  have hh : R ≤ ‖(γ u).1‖ :=
    (le_max_left R M).trans (le_of_sq_le_sq hy.ge (norm_nonneg _))
  exact mul_neg_of_pos_of_neg (by norm_num) (hR _ (he u hu.1) hh)

end Stability.Tracking.Centered

namespace Stability.Tracking.Centered
open Plane

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {f : E → E} {F : E × (ι → ℝ) → E × (ι → ℝ)} {d : ι → ℝ}

/-- Here D = n+2. For fixed bounds on the centered moments the radial
part of the unperturbed field dominates the polynomial error term. -/
theorem inward {n : ℕ} {c r : ℝ} (hc : 0 < c)
    (hf : ∀ x, r ≤ ‖x‖ → inner ℝ x (f x) ≤ -c * ‖x‖^(n+3))
    (hp : ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖z.2‖ ≤ M →
      ‖(F z).1 - f z.1‖ ≤ K*(1 + ‖z.1‖^n)) (M : ℝ) (hM : 0 ≤ M) :
    ∃ R : ℝ, ∀ z, ‖z.2‖ ≤ M → R ≤ ‖z.1‖ → inner ℝ z.1 (F z).1 < 0 := by
  obtain ⟨K,hk,hb⟩ := hp M hM
  refine ⟨max r (max 1 (2*K/c+1)),fun z hz hx => ?_⟩
  obtain ⟨hr,h₁⟩ := max_le_iff.mp hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁
  have hv := (real_inner_le_norm z.1 ((F z).1-f z.1)).trans
    (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _))
  rw [inner_sub_right] at hv
  have h₃ : 2*K < c * ‖z.1‖^2 := by
    have hd : 2*K/c < ‖z.1‖^2 := by nlinarith
    exact (div_lt_iff₀' hc).mp hd
  have hh : 0 < ‖z.1‖ := by linarith
  have hh' := mul_lt_mul_of_pos_right h₃ (show 0 < ‖z.1‖^(n+1) by positivity)
  have hs := hf _ hr
  rw [show n+3 = n+1+2 by omega,pow_add _ (n+1),pow_succ] at hs
  rw [pow_succ] at hh'
  linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ h₁ (n := n))
    (show 0 ≤ K*‖z.1‖ by positivity)]

theorem gas_of_growth [ProperSpace E] (h : Centered f F d) (A : Cutoff f F)
    (he : ∀ x, ∃ γ, ODE.Solves F x γ)
    {n : ℕ} {c r : ℝ} (hc : 0 < c)
    (hf : ∀ x, r ≤ ‖x‖ → inner ℝ x (f x) ≤ -c * ‖x‖^(n+3))
    (hp : ∀ M : ℝ, 0 ≤ M → ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖z.2‖ ≤ M →
      ‖(F z).1 - f z.1‖ ≤ K*(1 + ‖z.1‖^n))
    (hg : ODE.GAS f) : ODE.GAS F := by
  refine h.gas A.lip (A.ls hg.1) (fun x => ?_) hg
  obtain ⟨γ,hγ⟩ := he x
  obtain ⟨L,hL⟩ := h.bounded (inward hc hf hp) ‖x‖ (norm_nonneg _)
  exact ⟨γ,L,hγ,hL x γ le_rfl hγ⟩

end Stability.Tracking.Centered
