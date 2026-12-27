import Mathlib

/-! # First exit through a box with a forward coordinate

Only the compositions with the selected curve are differentiated.
The height prevents a path ending at a nonpositive level from staying
inside. The transverse code is unchanged up to the first exit. -/
namespace Stability.Period.Routing.Chart.Segment
open Set

variable {E V : Type*} [NormedAddCommGroup E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : ℝ → E} {a b : ℝ}
  {N O : Set E} {H : E → ℝ} {c : E → V}

theorem box_first_exit (hlt : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hn : MapsTo γ (Icc a b) N) (hopen : IsOpen O) (hstart : γ a ∈ O)
    (hzero : H (γ a) = 0) (hend : γ b ∈ closure O → H (γ b) ≤ 0)
    (hd : ∀ t ∈ Icc a b, γ t ∈ closure O → ∃ r, 0 < r ∧ HasDerivAt (H ∘ γ) r t)
    (hc : ∀ t ∈ Icc a b, γ t ∈ closure O → HasDerivAt (c ∘ γ) 0 t) :
    ∃ t ∈ Ioc a b, MapsTo γ (Ico a t) O ∧ γ t ∈ frontier O ∩ N ∧
      ∀ s ∈ Ioc a t, 0 < H (γ s) ∧ c (γ s) = c (γ a) := by
  have rise {t : ℝ} (ht : a < t) (hb : t ≤ b) (hm : MapsTo γ (Icc a t) (closure O)) :
      0 < H (γ t) := by
    have drift (s) (hs : s ∈ Icc a t) := hd s (Icc_subset_Icc le_rfl hb hs) (hm hs)
    have hs : StrictMonoOn (H ∘ γ) (Icc a t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro s h
        exact (drift s h).choose_spec.2.continuousAt.continuousWithinAt
      intro s h
      obtain ⟨r,hr,hder⟩ := drift s (interior_subset h)
      rwa [hder.deriv]
    rw [← hzero]
    exact hs (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  let K := Icc a b ∩ γ ⁻¹' Oᶜ
  have compact : IsCompact K := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl) inter_subset_left
  have nonempty : K.Nonempty := by
    by_contra he
    have hm : MapsTo γ (Icc a b) (closure O) := by
      intro s hs
      apply subset_closure
      by_contra hx
      exact he ⟨s,hs,hx⟩
    exact (hend (hm (right_mem_Icc.mpr hlt.le))).not_gt (rise hlt le_rfl hm)
  obtain ⟨t,⟨⟨ha,hb⟩,hout⟩,hmin⟩ := compact.exists_isLeast nonempty
  have hat : a < t := ha.lt_of_ne (by rintro rfl; exact hout hstart)
  have hin : MapsTo γ (Ico a t) O := by
    intro s hs
    by_contra hx
    exact hs.2.not_ge (hmin (show s ∈ K from ⟨⟨hs.1,hs.2.le.trans hb⟩,hx⟩))
  have hcl : MapsTo γ (Icc a t) (closure O) := by
    intro s hs
    have cont : ContinuousWithinAt γ (Ico a t) s :=
      (hγ s (Icc_subset_Icc le_rfl hb hs)).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hb))
    exact closure_mono hin.image_subset (cont.mem_closure_image (by rwa [closure_Ico hat.ne]))
  rw [hopen.frontier_eq]
  refine ⟨t,⟨hat,hb⟩,hin,⟨⟨hcl (right_mem_Icc.mpr ha),hout⟩,hn ⟨ha,hb⟩⟩,?_⟩
  intro s hs
  have deriv (u) (hu : u ∈ Icc a t) := hc u (Icc_subset_Icc le_rfl hb hu) (hcl hu)
  refine ⟨rise hs.1 (hs.2.trans hb) (hcl.mono_left (Icc_subset_Icc le_rfl hs.2)),?_⟩
  apply (convex_Icc a t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := c ∘ γ)
    (fun u hu => (deriv u hu).differentiableAt.differentiableWithinAt) ?_
    (Ioc_subset_Icc_self hs) (left_mem_Icc.mpr ha)
  intro u hu
  rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc hat u hu) (deriv u hu).differentiableAt]
  simp [(deriv u hu).hasFDerivAt.fderiv]

theorem box_exit [NormedSpace ℝ E] (hlt : a < b) (hγ : ContinuousOn γ (Icc a b))
    (hn : MapsTo γ (Icc a b) N) (hopen : IsOpen O) (hstart : γ a ∈ O)
    (hzero : H (γ a) = 0) (hend : γ b ∈ closure O → H (γ b) ≤ 0)
    (hd : ∀ t ∈ Icc a b, γ t ∈ closure O → ∃ r, 0 < r ∧ HasDerivAt (H ∘ γ) r t)
    (hc : ∀ t ∈ Icc a b, γ t ∈ closure O → HasDerivAt (c ∘ γ) 0 t) :
    ∃ t ∈ Ioc a b, γ t ∈ frontier O ∩ N ∧ 0 < H (γ t) ∧ c (γ t) = c (γ a) := by
  obtain ⟨t,ht,_,hx,hs⟩ := box_first_exit hlt hγ hn hopen hstart hzero hend hd hc
  exact ⟨t,ht,hx,hs t ⟨ht.1,le_rfl⟩⟩

end Stability.Period.Routing.Chart.Segment
