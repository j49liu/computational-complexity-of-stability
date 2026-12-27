import Stability.Section06.PeriodPlane
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Simultaneous approximation of a function and its first derivative

Choose a single bump radius by continuity of the first jet on the compact
set. Differentiating on the compactly supported factor leaves the same
normalized bump in both convolution estimates.
-/
noncomputable section
namespace Stability.Period.Routing
open Filter MeasureTheory ContinuousLinearMap
open scoped Convolution Topology

variable {ι : Type} [Fintype ι] {K : Set (Point ι)}

private theorem bump_fderiv (μ : Measure (Point ι)) [μ.IsAddHaarMeasure]
    (b : ContDiffBump (0 : Point ι)) {f : Point ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (x : Point ι) :
    fderiv ℝ (b.normed μ ⋆[lsmul ℝ ℝ, μ] f) x =
      (b.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have hd := hs.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    ((b.continuous_normed (μ := μ)).locallyIntegrable (μ := μ)) hf x
  exact hd.fderiv

theorem mollify (hk : IsCompact K) (μ : Measure (Point ι)) [μ.IsAddHaarMeasure]
    {f : Point ι → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∃ φ : Point ι → ℝ, Continuous φ ∧ Close K ε f (φ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hd := hf.continuous_fderiv one_ne_zero
  have hj : Continuous (jet f) := hf.continuous.prodMk hd
  obtain ⟨δ,hδ,h⟩ := compact_transfer (A := fun _ => True) (g := jet f)
    hk (fun _ _ => Eventually.of_forall fun _ => trivial) (fun _ _ => hj.continuousAt)
    (half_pos he)
  let b : ContDiffBump (0 : Point ι) := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  refine ⟨b.normed μ,b.continuous_normed,?_⟩
  intro x hx
  have hu (y) (hy : y ∈ Metric.ball x b.rOut) :
      dist (f y) (f x) ≤ ε/2 ∧ dist (fderiv ℝ f y) (fderiv ℝ f x) ≤ ε/2 := by
    have h' := (h x hx y (by rw [dist_comm]; exact hy)).2.le
    rw [dist_comm,jet,jet,Prod.dist_eq,max_le_iff] at h'
    exact h'
  rw [dist_comm,jet,jet,Prod.dist_eq,max_lt_iff,bump_fderiv μ b hf hs]
  exact ⟨(b.dist_normed_convolution_le (μ := μ) hf.continuous.aestronglyMeasurable
      (fun y hy => (hu y hy).1)).trans_lt (half_lt_self he),
    (b.dist_normed_convolution_le (μ := μ) hd.aestronglyMeasurable
      (fun y hy => (hu y hy).2)).trans_lt (half_lt_self he)⟩

end Stability.Period.Routing
