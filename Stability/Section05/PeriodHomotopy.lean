import Stability.Section05.PeriodVariation

/-! # Flat transport and moving endpoints

For a flat matrix-valued form, the two endpoint terms give the
variation of the fundamental matrix. A fixed-endpoint deformation
preserves transport. For closed loops with moving base point the two
terms instead give a commutator, and the solutions are conjugate. -/
noncomputable section
namespace Stability.Period
open Picard Filter Set Topology

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E]
variable {s : ℝ} {A D U : ℝ → ℝ → E}

theorem Parallel.variation_of_flat {S : ℝ → E}
    (ha : Variation.Joint A s) (hd : Variation.Joint D s)
    (hA : ∀ᶠ r in 𝓝 s, ∀ t ∈ Picard.I, HasDerivAt (fun b => A b t) (D r t) r)
    (hu : ∀ᶠ r in 𝓝 s, Parallel (A r) (U r))
    (hs : ∀ t ∈ Picard.I, HasDerivAt S (D s t + A s t * S t - S t * A s t) t) :
    HasDerivAt (fun r => U r 1) (S 1 * U s 1 - U s 1 * S 0) s := by
  apply Variation.endpoint (V := fun t => S t * U s t - U s t * S 0) ha hd hA hu
  · simp [hu.self_of_nhds.1]
  intro t ht
  have hw := hu.self_of_nhds.2 t ht
  convert! ((hs t ht).mul hw).sub (hw.mul_const (S 0)) using 1
  noncomm_ring

theorem Parallel.homotopy {S : ℝ → ℝ → E}
    (ha : ∀ s ∈ Picard.I, Variation.Joint A s) (hd : ∀ s ∈ Picard.I, Variation.Joint D s)
    (hA : ∀ᶠ r in 𝓝ˢ Picard.I, ∀ t ∈ Picard.I, HasDerivAt (fun b => A b t) (D r t) r)
    (hu : ∀ᶠ r in 𝓝ˢ Picard.I, Parallel (A r) (U r))
    (hs : ∀ s ∈ Picard.I, ∀ t ∈ Picard.I,
      HasDerivAt (S s) (D s t + A s t * S s t - S s t * A s t) t)
    (hz : ∀ s ∈ Picard.I, S s 0 = 0 ∧ S s 1 = 0) :
    U 0 1 = U 1 1 := by
  apply Angle.endpoints (f := fun s => U s 1) zero_le_one
  intro s h
  have he := nhds_le_nhdsSet h
  simpa [(hz s h).1,(hz s h).2] using variation_of_flat (ha s h) (hd s h)
    (hA.filter_mono he) (hu.filter_mono he) (hs s h)

variable [CompleteSpace E]

theorem inverse_exists {A : ℝ → E} (ha : ContinuousOn A Picard.I) :
    ∃ Q, Q 0 = 1 ∧ ∀ t ∈ Picard.I, HasDerivAt Q (-(Q t * A t)) t := by
  obtain ⟨K,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn ha
  have hr : Regular (fun t x => -(x * A t)) (max K 0) := by
    refine ⟨le_max_right _ _,fun y hy => (hy.mul ha.domRestrict).neg,?_⟩
    intro t ht x y
    rw [← neg_sub',norm_neg,← sub_mul,mul_comm (max K 0)]
    exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      ((hk t ht).trans (le_max_left K 0)) (norm_nonneg _))
  exact exists_solution hr 1

theorem commutator_conjugate [IsDedekindFiniteMonoid E] {S V : ℝ → E}
    (hc : ContinuousOn S Picard.I)
    (hv : ∀ t ∈ Picard.I, HasDerivAt V (S t * V t - V t * S t) t) :
    ∃ P Q : E, P * Q = 1 ∧ V 1 = Q * V 0 * P := by
  obtain ⟨P,hp,dp⟩ := parallel_exists hc
  obtain ⟨Q,hq,dq⟩ := inverse_exists hc
  have hi : Q 1 * P 1 = 1 := by
    have he : Q 0 * P 0 = Q 1 * P 1 := by
      apply Angle.endpoints (f := fun t => Q t * P t) zero_le_one
      intro t ht
      convert! (dq t ht).mul (dp t ht) using 1
      noncomm_ring
    simp [← he,hq,hp]
  have he : Q 0 * V 0 * P 0 = Q 1 * V 1 * P 1 := by
    apply Angle.endpoints (f := fun t => Q t * V t * P t) zero_le_one
    intro t ht
    convert! ((dq t ht).mul (hv t ht)).mul (dp t ht) using 1
    simp only [Pi.mul_apply]
    noncomm_ring
  rw [hp,hq,one_mul,mul_one] at he
  have hi' := mul_eq_one_comm.mp hi
  refine ⟨Q 1,P 1,hi,?_⟩
  rw [he,← mul_assoc,← mul_assoc,hi',one_mul,mul_assoc,hi',mul_one]

theorem conjugate_on [IsDedekindFiniteMonoid E] {S V : ℝ → E} {B : Set ℝ}
    (hb : Convex ℝ B) (hc : ContinuousOn S B)
    (hv : ∀ s ∈ B, HasDerivAt V (S s * V s - V s * S s) s)
    {a b : ℝ} (ha : a ∈ B) (hb' : b ∈ B) :
    ∃ P Q : E, P * Q = 1 ∧ V b = Q * V a * P := by
  let L := fun t : ℝ => (1-t)*a + t*b
  have hl : MapsTo L Picard.I B := fun t ht =>
    hb ha hb' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hd (t : ℝ) : HasDerivAt L (b-a) t := by
    convert! (((hasDerivAt_id' t).const_sub 1).mul_const a).add
      ((hasDerivAt_id' t).mul_const b) using 1
    ring
  have hs : ContinuousOn (fun t => (b-a) • S (L t)) Picard.I :=
    (hc.comp (by unfold L; fun_prop) hl).const_smul _
  have h : ∀ t ∈ Picard.I, HasDerivAt (V ∘ L)
      ((b-a) • S (L t) * V (L t) - V (L t) * (b-a) • S (L t)) t := by
    intro t ht
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (hv _ (hl ht)).scomp t (hd t)
  simpa [L] using commutator_conjugate hs h

end Stability.Period
