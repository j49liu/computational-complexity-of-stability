import Mathlib

/-! # A two-sided reference flow for the tracking estimate

The field is bounded and globally Lipschitz on a Banach space. We use
uniqueness on overlapping intervals to construct entire trajectories.
Grönwall's inequality for the field and its negative controls both
directions of time. -/

noncomputable section

namespace Stability.Tracking

open Set
open scoped NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E} {l : ℝ≥0}

private theorem forward_estimate (hl : LipschitzWith l g) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t) (hy : ∀ t, HasDerivAt y (g (y t)) t)
    {s : ℝ} (hs : 0 ≤ s) :
    dist (x s) (y s) ≤ Real.exp ((l : ℝ)*s) * dist (x 0) (y 0) := by
  have hb := dist_le_of_trajectories_ODE (v := fun _ => g) (a := 0) (b := s)
    (f := x) (g := y) (fun _ => hl)
    (fun t _ => (hx t).continuousAt.continuousWithinAt)
    (fun t _ => (hx t).hasDerivWithinAt)
    (fun t _ => (hy t).continuousAt.continuousWithinAt)
    (fun t _ => (hy t).hasDerivWithinAt) le_rfl s (right_mem_Icc.mpr hs)
  simpa only [sub_zero, mul_comm (dist (x 0) (y 0))] using hb

theorem reference_estimate (hl : LipschitzWith l g) {x y : ℝ → E}
    (hx : ∀ t, HasDerivAt x (g (x t)) t) (hy : ∀ t, HasDerivAt y (g (y t)) t)
    (s : ℝ) :
    dist (x s) (y s) ≤ Real.exp ((l : ℝ)*|s|) * dist (x 0) (y 0) := by
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact forward_estimate hl hx hy hs
  have rev (z : ℝ → E) (hz : ∀ t, HasDerivAt z (g (z t)) t) (t : ℝ) :
      HasDerivAt (fun u => z (-u)) (-g (z (-t))) t := by
    simpa [Function.comp_def] using (hz (-t)).scomp t (hasDerivAt_neg t)
  simpa [abs_of_nonpos hs] using
    forward_estimate (g := fun p => -g p) hl.neg (x := fun u => x (-u)) (y := fun u => y (-u))
      (rev x hx) (rev y hy) (neg_nonneg.mpr hs)

variable [CompleteSpace E]

theorem reference_trajectory (hl : LipschitzWith l g) (hb : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B)
    (p : E) : ∃ x : ℝ → E, x 0 = p ∧ ∀ t, HasDerivAt x (g (x t)) t := by
  obtain ⟨B,hB⟩ := hb
  let L := Real.toNNReal B
  have loc (T : ℝ) (hT : 0 < T) :
      ∃ x : ℝ → E, x 0 = p ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt x (g (x t)) t := by
    have h : IsPicardLindelof (fun _ => g)
        (⟨0,neg_nonpos.mpr hT.le,hT.le⟩ : Icc (-T) T) p
        (Real.toNNReal (L*T)) 0 L l := by
      refine ⟨fun _ _ => hl.lipschitzOnWith,fun _ _ => continuousOn_const,
        fun _ _ y _ => (hB y).trans (Real.le_coe_toNNReal B),?_⟩
      simp [mul_nonneg L.coe_nonneg hT.le]
    obtain ⟨x,hx,hd⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨x,hx,fun t ht => (hd _ (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using fun t : ℝ => loc (|t|+1) (by positivity)
  let x (s : ℝ) := u s s
  have hm (t : ℝ) : t ∈ Ioo (-(|t|+1)) (|t|+1) :=
    ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
  have he (t s : ℝ) (hs : s ∈ Ioo (-(|t|+1)) (|t|+1)) : x s = u t s := by
    let a := max (-(|t|+1)) (-(|s|+1))
    let b := min (|t|+1) (|s|+1)
    have h₀ : (0:ℝ) ∈ Ioo a b :=
      ⟨max_lt (neg_lt_zero.mpr (by positivity)) (neg_lt_zero.mpr (by positivity)),
        lt_min (by positivity) (by positivity)⟩
    have h₁ : Ioo a b ⊆ Ioo (-(|s|+1)) (|s|+1) :=
      Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    have h₂ : Ioo a b ⊆ Ioo (-(|t|+1)) (|t|+1) :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => g) (s := fun _ => univ)
      (fun _ _ => hl.lipschitzOnWith) h₀
      (fun _ h => ⟨hd s _ (h₁ h),mem_univ _⟩)
      (fun _ h => ⟨hd t _ (h₂ h),mem_univ _⟩) ((hu s).trans (hu t).symm)
      (show s ∈ Ioo a b from ⟨max_lt hs.1 (hm s).1,lt_min hs.2 (hm s).2⟩)
  refine ⟨x,hu 0,fun t => ?_⟩
  exact (hd t t (hm t)).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem (hm t)).mono (he t))

theorem reference_flow (hl : LipschitzWith l g) (hb : ∃ B : ℝ, ∀ x, ‖g x‖ ≤ B) :
    ∃ G : ℝ × E → E, (∀ p, G (0,p) = p) ∧ (∀ s t p, G (s,G (t,p)) = G (s+t,p)) ∧
      (∀ s p q, dist (G (s,p)) (G (s,q)) ≤ Real.exp ((l:ℝ)*|s|) * dist p q) ∧
      ∀ p, HasDerivAt (fun t => G (t,p)) (g p) 0 := by
  choose x hz hd using reference_trajectory hl hb
  refine ⟨fun z => x z.2 z.1, hz, ?_, ?_, ?_⟩
  · intro s t p
    have h : x (x p t) = fun u => x p (u+t) := by
      apply ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => univ) (t₀ := 0)
        (fun _ => hl.lipschitzOnWith) (fun u => ⟨hd _ u,mem_univ _⟩)
      · intro u
        refine ⟨?_,mem_univ _⟩
        simpa [Function.comp_def] using
          (hd p (u+t)).scomp u ((hasDerivAt_id' u).add_const t)
      simp [hz]
    exact congrFun h s
  · intro s p q
    simpa [hz] using reference_estimate hl (hd p) (hd q) s
  · intro p
    simpa [hz] using hd p 0

end Stability.Tracking
