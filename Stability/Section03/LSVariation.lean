import Stability.Section03.LSKernel

/-! Partial turns. The pulse heights can grow arbitrarily fast
but the integral bound uses only the number of pulses. -/
noncomputable section
namespace Stability.Pulses
open Real Filter Set MeasureTheory intervalIntegral
variable {ι : Type} [Fintype ι] {T a b A : ℝ}

def envelope (T : ℝ) (N : ℕ) (α : ι → ℝ) (θ : ℝ) :=
  1 + ∑ i, kernel T N (α i) θ

theorem envelope_continuous (hT : 0 < T) (N : ℕ) (α : ι → ℝ) :
    Continuous (envelope T N α) :=
  continuous_const.add (continuous_finsetSum _ (fun i _ => kernel_continuous hT N (α i)))

theorem envelope_integral (hT : 0 < T) (N : ℕ) (α : ι → ℝ) (a : ℝ) :
    (∫ t in a..a+2*π, envelope T N α t) = (1 + Fintype.card ι) * (2*π) := by
  have hc (i : ι) := kernel_continuous hT N (α i)
  have hs : Continuous (fun t => ∑ i, kernel T N (α i) t) :=
    continuous_finsetSum _ (fun i _ => hc i)
  simp only [envelope]
  rw [integral_add intervalIntegrable_const (hs.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun i => kernel T N (α i))
      (fun i _ => (hc i).intervalIntegrable _ _)]
  simp [kernel_turn hT,add_mul]

theorem envelope_bound (hT : 0 < T) (N : ℕ) (α : ι → ℝ)
    (hab : a ≤ b) (hshort : b ≤ a + 2*π) :
    (∫ t in a..b, envelope T N α t) ≤ (1 + Fintype.card ι) * (2*π) := by
  rw [← envelope_integral hT N α a]
  refine intervalIntegral.integral_mono_interval le_rfl hab hshort ?_
    ((envelope_continuous hT N α).intervalIntegrable _ _)
  exact Eventually.of_forall fun θ => add_nonneg zero_le_one
    (Finset.sum_nonneg fun _ _ => (kernel_pos hT).le)

/-- A pointwise radial bound on each generator gives a bound on every
short segment, including segments crossing the clock origin. -/
theorem variation {x v : ℝ → ℝ} (hT : 0 < T) (hA : 0 ≤ A) (N : ℕ) (α : ι → ℝ)
    (hab : a ≤ b) (hshort : b ≤ a + 2*π)
    (hv : ContinuousOn v (Icc a b))
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (h : ∀ t ∈ Icc a b, |v t| ≤ A / T^2 * envelope T N α t) :
    |x b - x a| ≤ A / T^2 * ((1 + Fintype.card ι) * (2*π)) := by
  have hi : IntervalIntegrable v volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  rw [← integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) hi, ← Real.norm_eq_abs]
  have hc := (envelope_continuous hT N α).const_mul (A/T^2)
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_
    (hc.intervalIntegrable a b)).trans ?_
  · exact Eventually.of_forall fun t ht => h t (Ioc_subset_Icc_self ht)
  · rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (envelope_bound hT N α hab hshort) (by positivity)

/-- The estimate is local in the radial variable. Its use on the
larger strip rules out a first exit, then bounds the whole segment. -/
theorem variation_on_strip {x v : ℝ → ℝ} {R : ℝ}
    (hT : 0 < T) (hA : 0 ≤ A) (N : ℕ) (α : ι → ℝ)
    (hab : a ≤ b) (hshort : b ≤ a + 2*π)
    (hv : ContinuousOn v (Icc a b)) (hx : ∀ t ∈ Icc a b, HasDerivAt x (v t) t)
    (h : ∀ t ∈ Icc a b, |x t| ≤ R + 1 → |v t| ≤ A / T^2 * envelope T N α t)
    (hi : |x a| ≤ R) (hsmall : A / T^2 * ((1 + Fintype.card ι) * (2*π)) < 1) :
    |x b - x a| ≤ A / T^2 * ((1 + Fintype.card ι) * (2*π)) := by
  have hc : ContinuousOn (fun t => |x t|) (Icc a b) := (HasDerivAt.continuousOn hx).abs
  have safe : ∀ t ∈ Icc a b, |x t| ≤ R + 1 := by
    intro t ht
    by_contra! hbad
    let S := Icc a t ∩ (fun s => |x s|) ⁻¹' {R+1}
    have hs : IsCompact S := isCompact_Icc.of_isClosed_subset
      ((hc.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
    have hn : S.Nonempty :=
      (intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
        (show R + 1 ∈ Icc |x a| |x t| from ⟨by linarith,hbad.le⟩)).imp
          fun _ h' => ⟨h'.1,h'.2⟩
    obtain ⟨s,⟨hs₁,hs₂⟩,hfirst⟩ := hs.exists_isLeast hn
    change |x s| = R+1 at hs₂
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right (hs₁.2.trans ht.2)
    have hbound : ∀ u ∈ Icc a s, |x u| ≤ R + 1 := by
      intro u hu
      by_contra! hu'
      obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc hu.1
        (hc.mono (Icc_subset_Icc_right (hu.2.trans (hs₁.2.trans ht.2))))
        (show R + 1 ∈ Icc |x a| |x u| from ⟨by linarith,hu'.le⟩)
      have hsz := hfirst (show z ∈ S from ⟨⟨hz.1,hz.2.trans (hu.2.trans hs₁.2)⟩,hz'⟩)
      exact hu'.ne ((le_antisymm hz.2 (hu.2.trans hsz)) ▸ hz').symm
    have hv' := variation hT hA N α hs₁.1 ((hs₁.2.trans ht.2).trans hshort)
      (hv.mono hsub) (fun u hu => hx u (hsub hu)) (fun u hu => h u (hsub hu) (hbound u hu))
    linarith [abs_sub_abs_le_abs_sub (x s) (x a)]
  exact variation hT hA N α hab hshort hv hx (fun t ht => h t ht (safe t ht))

end Stability.Pulses
