import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # First entrance and decay in an angular tube

The derivative points strictly inward at the threshold. Once the
trajectory enters, multiplying by an integrating factor gives the
exponential bound on the entire remaining interval. -/
noncomputable section
namespace Stability.Uniform
open Set Real

variable {w : ℝ → ℝ} {a T η r : ℝ}

theorem tube_decay (hη : 0 < η) (hr : 0 < r) (ha : w a ≤ η)
    (hw : ∀ t ∈ Icc a T, DifferentiableAt ℝ w t)
    (hd : ∀ t ∈ Icc a T, w t ≤ η → deriv w t ≤ -2*r*w t) :
    ∀ t ∈ Icc a T, w t ≤ η * exp (-2*r*(t-a)) := by
  have hc : ContinuousOn w (Icc a T) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hb : ∀ t ∈ Icc a T, w t ≤ η := by
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => η) (B' := fun _ => 0)
      (f' := deriv w) hc
      (fun t ht => (hw t (Ico_subset_Icc_self ht)).hasDerivAt.hasDerivWithinAt)
      ha (fun t => hasDerivAt_const t η) ?_
    intro t ht he
    refine (hd t (Ico_subset_Icc_self ht) he.le).trans_lt ?_
    rw [he]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hr) hη
  let g (t : ℝ) := w t * exp (2*r*(t-a))
  let g' (t : ℝ) := (deriv w t + 2*r*w t) * exp (2*r*(t-a))
  have hg (t : ℝ) (ht : t ∈ Icc a T) : HasDerivAt g (g' t) t := by
    have hu := (((hasDerivAt_id' t).sub_const a).const_mul (2*r)).exp
    apply ((hw t ht).hasDerivAt.mul hu).congr_deriv
    unfold g'
    ring
  have hm : AntitoneOn g (Icc a T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Icc _ _)
      (HasDerivAt.continuousOn hg) (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hs := interior_subset ht
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hd t hs (hb t hs)]) (exp_pos _).le
  intro t ht
  have ht' := hm (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have h₀ : g a = w a := by simp [g]
  rw [neg_mul, neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact ht'.trans (h₀.trans_le ha)

theorem tube_entry (ht : 0 ≤ T) (hη : 0 < η) (hr : 0 < r)
    (hw : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ w t)
    (hd : ∀ t ∈ Icc 0 T, w t ≤ η → deriv w t ≤ -2*r*w t) :
    (∀ t ∈ Icc 0 T, η ≤ w t) ∨
    ∃ a ∈ Icc 0 T, (∀ t ∈ Ico 0 a, η ≤ w t) ∧
      ∀ t ∈ Icc a T, w t ≤ η * exp (-2*r*(t-a)) := by
  by_cases h₀ : w 0 ≤ η
  · exact .inr ⟨0, left_mem_Icc.mpr ht, by simp, tube_decay hη hr h₀ hw hd⟩
  by_cases h : ∀ t ∈ Icc 0 T, η ≤ w t
  · exact .inl h
  push Not at h
  obtain ⟨t, ht', htη⟩ := h
  have hc : ContinuousOn w (Icc 0 T) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have hs : IsCompact (Icc 0 T ∩ w ⁻¹' Iic η) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨a, ⟨ha, haη⟩, hfirst⟩ := hs.exists_isLeast ⟨t, ht', htη.le⟩
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
  refine .inr ⟨a, ha, ?_, tube_decay hη hr haη
    (fun s h => hw s (hsub h)) (fun s h => hd s (hsub h))⟩
  intro s hsa
  exact le_of_not_gt fun hbad =>
    hsa.2.not_ge (hfirst ⟨⟨hsa.1, hsa.2.le.trans ha.2⟩, hbad.le⟩)

end Stability.Uniform
