import Plane.Orbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Change of time for homogeneous fields

The physical time along an auxiliary trajectory is the integral of
a positive speed. Its image contains the whole forward axis if the
speed has a positive lower bound. Without that bound uniqueness still
identifies each finite auxiliary arc with a physical arc. -/
noncomputable section
namespace Stability.Uniform
open Plane Filter Set Topology MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {γ z : ℝ → E} {c : ℝ → ℝ}

def clock (c : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, c s

@[simp] theorem clock_zero (c : ℝ → ℝ) : clock c 0 = 0 := by simp [clock]

theorem clock_deriv (hc : Continuous c) (t : ℝ) : HasDerivAt (clock c) (c t) t :=
  integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem clock_mono (hc : Continuous c) (hp : ∀ t, 0 < c t) : StrictMono (clock c) :=
  strictMono_of_deriv_pos fun t => by rw [(clock_deriv hc t).deriv]; exact hp t

theorem clock_nonneg (hc : Continuous c) (hp : ∀ t, 0 < c t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ clock c t := by simpa using (clock_mono hc hp).monotone ht

private theorem clock_between (hc : Continuous c) {s t : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Icc 0 (clock c t)) :
    ∃ u ∈ Icc 0 t, clock c u = s := by
  apply intermediate_value_Icc ht (fun u _ => (clock_deriv hc u).continuousAt.continuousWithinAt)
  simpa using hs

/-- The inverse is only needed on the image of the clock. -/
theorem clock_curve (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (h : ∀ t, HasDerivAt γ (c t • f (γ t)) t) :
    ∃ v : ℝ → E, ∀ t, v (clock c t) = γ t ∧
      HasDerivAt v (f (γ t)) (clock c t) := by
  let τ := Function.invFun (clock c)
  have hτ : Function.LeftInverse τ (clock c) :=
    Function.leftInverse_invFun (clock_mono hc hp).injective
  refine ⟨γ ∘ τ, fun t => ⟨congrArg γ (hτ t), ?_⟩⟩
  have hd : HasStrictDerivAt (clock c) (c t) t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Eventually.of_forall (clock_deriv hc)) hc.continuousAt
  have hi := (hd.to_local_left_inverse (hp t).ne' (Eventually.of_forall hτ)).hasDerivAt
  simpa only [inv_smul_smul₀ (hp t).ne'] using
    (h t).scomp_of_eq (clock c t) hi (hτ t).symm

theorem clock_solution (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (h : ∀ t, HasDerivAt γ (c t • f (γ t)) t)
    (b : ℝ) (hb : 0 < b) (hl : ∀ t : ℝ, 0 ≤ t → b ≤ c t) :
    ∃ z : ℝ → E, ODE.Solves f (γ 0) z ∧
      (∀ s, 0 ≤ s → ∃ t, 0 ≤ t ∧ z s = γ t) ∧
      ∀ t, 0 ≤ t → ∃ s, 0 ≤ s ∧ z s = γ t := by
  obtain ⟨v, hv⟩ := clock_curve hc hp h
  have surj (s : ℝ) (hs : 0 ≤ s) : ∃ t, 0 ≤ t ∧ clock c t = s := by
    have ht := div_nonneg hs hb.le
    have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => b) ht
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun u hu => hl u hu.1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hb.ne'] at hle
    obtain ⟨u, hu, he⟩ := clock_between hc ht ⟨hs, hle⟩
    exact ⟨u, hu.1, he⟩
  refine ⟨v, ⟨by simpa using (hv 0).1, ?_⟩, ?_,
    fun t ht => ⟨clock c t, clock_nonneg hc hp ht, (hv t).1⟩⟩
  · intro s hs
    obtain ⟨u, _, rfl⟩ := surj s hs
    rw [(hv u).1]
    exact (hv u).2.hasDerivWithinAt
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := surj s hs
    exact ⟨u, hu, (hv u).1⟩

/-- A forward solution agrees at the prescribed physical time even if
the clock has finite total length. -/
theorem clock_agree_at (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (h : ∀ t, HasDerivAt γ (c t • f (γ t)) t)
    (hf : LocallyLipschitz f) (hz : ODE.Solves f (γ 0) z)
    (t : ℝ) (ht : 0 ≤ t) : z (clock c t) = γ t := by
  obtain ⟨v, hv⟩ := clock_curve hc hp h
  let T := clock c t
  have hT : 0 ≤ T := clock_nonneg hc hp ht
  have hv₀ : v 0 = γ 0 := by simpa using (hv 0).1
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt v (f (v s)) s := by
    obtain ⟨u, _, rfl⟩ := clock_between hc ht hs
    rw [(hv u).1]
    exact (hv u).2
  have hvc := HasDerivAt.continuousOn hd
  have hzc : ContinuousOn z (Icc 0 T) := hz.2.continuousOn.mono Icc_subset_Ici_self
  let S := z '' Icc 0 T ∪ v '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image_of_continuousOn hzc).union
    (isCompact_Icc.image_of_continuousOn hvc)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
    hf.locallyLipschitzOn
  have he : EqOn z v (Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => f)
      (s := fun _ => S) (K := K) (fun _ _ => hK)
      hzc (fun r hr => (hz.2 r hr.1).mono (Ici_subset_Ici.mpr hr.1))
      (fun r hr => Or.inl ⟨r,Ico_subset_Icc_self hr,rfl⟩)
      hvc (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt)
      (fun r hr => Or.inr ⟨r,Ico_subset_Icc_self hr,rfl⟩) (hz.1.trans hv₀.symm)
  exact (he (right_mem_Icc.mpr hT)).trans (hv t).1

theorem clock_agree (hc : Continuous c) (hp : ∀ t, 0 < c t)
    (h : ∀ t, HasDerivAt γ (c t • f (γ t)) t)
    (hf : LocallyLipschitz f) (hz : ODE.Solves f (γ 0) z)
    (t : ℝ) (ht : 0 ≤ t) : ∃ s, 0 ≤ s ∧ z s = γ t :=
  ⟨clock c t, clock_nonneg hc hp ht, clock_agree_at hc hp h hf hz t ht⟩

end Stability.Uniform
