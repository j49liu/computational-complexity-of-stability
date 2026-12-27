import Stability.Section08.Clock

/-! # Multiplication by the last coordinate

An orbit of a locally Lipschitz field cannot cross a stationary
hyperplane. On each bounded orbit off that hyperplane the reciprocal
speed is bounded below in absolute value. Its integral gives a change
of time onto the whole real axis, decreasing in the southern half-space.
No uniform separation of the orbit from the hyperplane is required. -/
noncomputable section
namespace Stability.Homogeneous
open Plane Set Filter Topology Stability.Uniform

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {w : E →L[ℝ] ℝ} {γ : ℝ → E} {B : ℝ}

/-- For a full trajectory, reaching a stationary point at any time
forces the trajectory to be constant in both time directions. -/
theorem stationary_orbit (hf : LocallyLipschitz F)
    (hd : ∀ t, HasDerivAt γ (F (γ t)) t) {s : ℝ} (hs : F (γ s) = 0) (t : ℝ) :
    γ t = γ s := by
  let a := min s t - 1
  let c := max s t + 1
  have h₁ : s ∈ Ioo a c := by simp only [mem_Ioo,a,c]; constructor <;> grind
  have h₂ : t ∈ Ioo a c := by simp only [mem_Ioo,a,c]; constructor <;> grind
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  let S := γ '' Icc a c
  have hS : IsCompact S := isCompact_Icc.image hc
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitzOn
  have he : EqOn γ (fun _ => γ s) (Ioo a c) := by
    refine ODE_solution_unique_of_mem_Ioo (v := fun _ => F) (s := fun _ => S)
      (fun _ _ => hK) h₁ (fun u hu => ⟨hd u,u,Ioo_subset_Icc_self hu,rfl⟩)
      (fun u _ => ⟨?_,s,Ioo_subset_Icc_self h₁,rfl⟩) rfl
    rw [hs]
    exact hasDerivAt_const _ _
  exact he h₂

private theorem stays_positive (hf : LocallyLipschitz F) (hz : ∀ x, w x = 0 → F x = 0)
    (hd : ∀ t, HasDerivAt γ (F (γ t)) t) (h₀ : 0 < w (γ 0)) (t : ℝ) : 0 < w (γ t) := by
  by_contra! h
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
    (w.continuous.comp hc).continuousOn (show 0 ∈ Icc (w (γ t)) (w (γ 0)) from ⟨h,h₀.le⟩)
  exact h₀.ne' ((congrArg w (stationary_orbit hf hd (hz _ hs) 0)).trans hs)

theorem weighted_lipschitz (hf : LocallyLipschitz F) (w : E →L[ℝ] ℝ) :
    LocallyLipschitz (fun x => w x • F x) :=
  (isBoundedBilinearMap_smul (E := E) (𝕜 := ℝ) (A := ℝ)).contDiff.locallyLipschitz.comp
    (w.lipschitzWith.locallyLipschitz.prodMk hf)

private theorem clock_bijective {c : ℝ → ℝ} (hc : Continuous c) {a : ℝ} (ha : 0 < a)
    (hl : ∀ t, a ≤ c t) : Function.Bijective (clock c) := by
  have hmono : Monotone (fun t => clock c t - t*a) := by
    have h (t : ℝ) : HasDerivAt (fun s => clock c s - s*a) (c t - a) t := by
      simpa using! (clock_deriv hc t).fun_sub ((hasDerivAt_id' t).mul_const a)
    exact monotone_of_deriv_nonneg (fun t => (h t).differentiableAt)
      (fun t => by rw [(h t).deriv]; exact sub_nonneg.mpr (hl t))
  have h₁ : Tendsto (clock c) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_mul_const ha)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa [sub_nonneg] using hmono ht
  have h₂ : Tendsto (clock c) atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.atBot_mul_const ha)
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    simpa [sub_nonpos] using hmono ht
  have hd : Continuous (clock c) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv hc t).continuousAt
  exact ⟨(clock_mono hc (fun t => ha.trans_le (hl t))).injective,hd.surjective h₁ h₂⟩

private theorem positive_orbit (hd : ∀ t, HasDerivAt γ (F (γ t)) t)
    (hb : ∀ t, ‖γ t‖ ≤ B) (hp : ∀ t, 0 < w (γ t)) :
    ∃ (δ : ℝ → E) (τ : ℝ → ℝ), τ 0 = 0 ∧ StrictMono τ ∧ Function.Bijective τ ∧
      (∀ s, HasDerivAt δ (w (δ s) • F (δ s)) s) ∧ ∀ t, δ (τ t) = γ t := by
  let c (t : ℝ) := (w (γ t))⁻¹
  have hc : Continuous c := (w.continuous.comp (continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt))).inv₀ fun t => (hp t).ne'
  have hc' (t : ℝ) : 0 < c t := inv_pos.mpr (hp t)
  have hM (t : ℝ) : w (γ t) ≤ ‖w‖ * B :=
    (le_abs_self _).trans ((w.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb t) (norm_nonneg _)))
  have hB := (hp 0).trans_le (hM 0)
  have hm := clock_bijective hc (inv_pos.mpr hB) (fun t =>
    (inv_le_inv₀ hB (hp t)).mpr (hM t))
  obtain ⟨δ,hδ⟩ := clock_curve (f := fun x => w x • F x) (γ := γ) hc hc' (fun t => by
    rw [show c t = (w (γ t))⁻¹ from rfl,inv_smul_smul₀ (hp t).ne']
    exact hd t)
  refine ⟨δ,clock c,clock_zero _,clock_mono hc hc',hm,?_,fun t => (hδ t).1⟩
  intro s
  obtain ⟨t,rfl⟩ := hm.2 s
  rw [(hδ t).1]
  exact (hδ t).2

/-- The same states occur at all real times after multiplication by a
linear coordinate. The new time of an old state is `τ t`. -/
theorem reverse_orbit (hf : LocallyLipschitz F) (hz : ∀ x, w x = 0 → F x = 0)
    (hd : ∀ t, HasDerivAt γ (F (γ t)) t) (hb : ∀ t, ‖γ t‖ ≤ B) :
    ∃ (δ : ℝ → E) (τ : ℝ → ℝ), τ 0 = 0 ∧ Function.Bijective τ ∧
      (0 < w (γ 0) → StrictMono τ) ∧ (w (γ 0) < 0 → StrictAnti τ) ∧
      (∀ s, HasDerivAt δ (w (δ s) • F (δ s)) s) ∧ ∀ t, δ (τ t) = γ t := by
  rcases lt_trichotomy 0 (w (γ 0)) with hn|he|hs
  · obtain ⟨δ,τ,h₀,hm,hb',hδ,ht⟩ := positive_orbit hd hb (stays_positive hf hz hd hn)
    exact ⟨δ,τ,h₀,hb',fun _ => hm,fun h => (hn.not_ge h.le).elim,hδ,ht⟩
  · have h₀ := hz _ he.symm
    refine ⟨fun _ => γ 0,id,rfl,Function.bijective_id,fun _ => strictMono_id,
      fun h => (h.ne he.symm).elim,fun t => ?_,fun t => (stationary_orbit hf hd h₀ t).symm⟩
    rw [h₀,smul_zero]
    exact hasDerivAt_const _ _
  have hneg : ∀ x, (-w) x = 0 → F x = 0 := fun x e => hz x (neg_eq_zero.mp e)
  obtain ⟨δ,τ,h₀,hm,hb',hδ,ht⟩ :=
    positive_orbit hd hb (stays_positive hf hneg hd (neg_pos.mpr hs))
  refine ⟨fun s => δ (-s),fun t => -τ t,by simp [h₀],?_,
    fun h => (hs.not_ge h.le).elim,fun _ => hm.neg,?_,?_⟩
  · refine ⟨hm.neg.injective,fun t => ?_⟩
    obtain ⟨u,hu⟩ := hb'.2 (-t)
    exact ⟨u,by simp [hu]⟩
  · intro s
    simpa [Function.comp_def] using! (hδ (-s)).scomp s (hasDerivAt_id' s).neg
  intro t
  simp only [neg_neg,ht]

end Stability.Homogeneous
