import Stability.Section08.Clock

/-! # A nonnegative clock on a finite arc

The clock may stop inside the interval. Uniqueness for the scaled
equation compares the two paths without inverting the clock. Integral
substitution then gives the change of the squared clock speed. -/

noncomputable section
namespace Stability.Uniform
open Plane Set intervalIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ} {a b : ℝ}

/-- Extending the speed by its endpoint values supplies ordinary
derivatives of the clock at both endpoints. -/
private theorem finite_clock (hab : a ≤ b) (hp : ∀ t ∈ Icc a b, 0 ≤ z t)
    (hc : ContinuousOn z (Icc a b)) :
    ∃ τ : ℝ → ℝ, τ a = 0 ∧ τ b = (∫ t in a..b, z t) ∧
      MapsTo τ (Ici a) (Ici 0) ∧ ∀ t ∈ Icc a b, HasDerivAt τ (z t) t := by
  let p (t : ℝ) := max a (min b t)
  have hm (t) : p t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have he (t) (ht : t ∈ Icc a b) : p t = t :=
    (congrArg (max a) (min_eq_right ht.2)).trans (max_eq_right ht.1)
  have hc' : Continuous (z ∘ p) := hc.comp_continuous (by unfold p; fun_prop) hm
  refine ⟨fun t => ∫ s in a..t, (z ∘ p) s, by simp, integral_congr ?_, ?_, fun t ht => ?_⟩
  · rw [uIcc_of_le hab]
    exact fun t ht => congrArg z (he t ht)
  · intro t ht
    exact integral_nonneg (show a ≤ t from ht) (fun s _ => hp (p s) (hm s))
  · exact (integral_hasDerivAt_right (hc'.intervalIntegrable a t)
      (hc'.stronglyMeasurableAtFilter _ _) hc'.continuousAt).congr_deriv (congrArg z (he t ht))

private theorem timed_comparison (hf : LocallyLipschitz f) (hc : ContinuousOn z (Icc a b))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t • f (x t)) t)
    {γ : ℝ → E} (hγ : ODE.Solves f (x a) γ) {τ : ℝ → ℝ} (ha : τ a = 0)
    (hm : MapsTo τ (Ici a) (Ici 0)) (hd : ∀ t ∈ Icc a b, HasDerivAt τ (z t) t) :
    EqOn x (γ ∘ τ) (Icc a b) := by
  have hxc := HasDerivAt.continuousOn hx
  have hyc := hγ.2.continuousOn.comp (HasDerivAt.continuousOn hd)
    (hm.mono_left Icc_subset_Ici_self)
  let S := x '' Icc a b ∪ (γ ∘ τ) '' Icc a b
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hxc).union
    (isCompact_Icc.image_of_continuousOn hyc)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS hf.locallyLipschitzOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl (t) (ht : t ∈ Ico a b) :
      LipschitzOnWith (B.toNNReal * K) (fun y => z t • f y) S := by
    refine LipschitzOnWith.of_dist_le_mul (fun y hy w hw => ?_)
    rw [dist_smul₀, NNReal.coe_mul, mul_assoc]
    exact mul_le_mul ((hB t (Ico_subset_Icc_self ht)).trans (Real.le_coe_toNNReal B))
      (hK.dist_le_mul _ hy _ hw) dist_nonneg (by positivity)
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t y => z t • f y)
    (s := fun _ => S) hl hxc
    (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩) hyc ?_
    (fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩) (by simp [ha, hγ.1])
  intro t ht
  exact (hγ.2 _ (hm ht.1)).scomp t (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt
    (hm.mono_left (Ici_subset_Ici.mpr ht.1))

theorem positive_clock_data (hf : LocallyLipschitz f) (hV : Continuous V) (hab : a ≤ b)
    (hp : ∀ t ∈ Icc a b, 0 ≤ z t)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (V (x t)) t)
    {γ : ℝ → E} (hγ : ODE.Solves f (x a) γ) :
    0 ≤ (∫ t in a..b, z t) ∧ x b = γ (∫ t in a..b, z t) ∧
      z b ^ 2 = z a ^ 2 + 2 * ∫ s in (0:ℝ)..(∫ t in a..b, z t), V (γ s) := by
  have hc := HasDerivAt.continuousOn hz
  obtain ⟨τ, ha, hb, hm, hd⟩ := finite_clock hab hp hc
  have he := timed_comparison hf hc hx hγ ha hm hd
  rw [← hb]
  refine ⟨hm hab, he (right_mem_Icc.mpr hab), ?_⟩
  have hg : ContinuousOn (V ∘ γ) (τ '' Icc a b) :=
    (hV.comp_continuousOn hγ.2.continuousOn).mono (hm.mono_left Icc_subset_Ici_self).image_subset
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hi := integral_comp_mul_deriv' (a := a) (b := b) (f := τ) (f' := z) (g := V ∘ γ)
    (by rwa [hu]) (by rwa [hu]) (by rwa [hu])
  rw [ha] at hi
  have hc' : ContinuousOn (fun t => 2 * (((V ∘ γ) ∘ τ) t * z t)) (Icc a b) :=
    continuousOn_const.mul ((hg.comp (HasDerivAt.continuousOn hd) (mapsTo_image τ _)).mul hc)
  have hd' (t) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => z s ^ 2) (2 * (((V ∘ γ) ∘ τ) t * z t)) t := by
    rw [hu] at ht
    apply ((hz t ht).fun_pow 2).congr_deriv
    rw [he ht]
    simp only [Function.comp_apply]
    norm_num
    ring
  have h := integral_eq_sub_of_hasDerivAt hd' (hc'.intervalIntegrable_of_Icc hab)
  rw [integral_const_mul, hi] at h
  exact (sub_eq_iff_eq_add'.mp h.symm)

theorem positive_clock_exact (hf : LocallyLipschitz f) (hV : Continuous V) (hab : a ≤ b)
    (hp : ∀ t ∈ Icc a b, 0 ≤ z t)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (V (x t)) t)
    {γ : ℝ → E} (hγ : ODE.Solves f (x a) γ) :
    z b ^ 2 = z a ^ 2 + 2 * ∫ s in (0:ℝ)..(∫ t in a..b, z t), V (γ s) :=
  (positive_clock_data hf hV hab hp hx hz hγ).2.2

theorem positive_clock (hf : LocallyLipschitz f) (hV : Continuous V) (hab : a ≤ b)
    (hp : ∀ t ∈ Icc a b, 0 ≤ z t)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (V (x t)) t)
    {γ : ℝ → E} (hγ : ODE.Solves f (x a) γ) :
    ∃ T : ℝ, 0 ≤ T ∧ x b = γ T ∧ z b ^ 2 = z a ^ 2 + 2 * ∫ s in (0:ℝ)..T, V (γ s) :=
  ⟨_, positive_clock_data hf hV hab hp hx hz hγ⟩

end Stability.Uniform
