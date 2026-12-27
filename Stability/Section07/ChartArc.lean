import Stability.Section07.ChartClock

/-! # A lower bound on the time from the success disk to the second inspection -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport
namespace Chart
variable {K : ℝ} {F : Constants K} {P : Chart} {r : ℚ} {e i n : ℕ} {x y : ℝ} {v : ℝ → U}

/-- An actual finite passage, with one-sided derivatives at its ends. -/
structure Arc (P : Chart) (F : Constants K) (e n : ℕ) where
  D : ℝ
  path : ℝ → U
  first : P.hit (path 0)
  live : ∀ s ∈ Icc 0 D, path s ∈ P.C
  move : ∀ s ∈ Icc 0 D, HasDerivWithinAt path (P.G (path s)) (Icc 0 D) s
  inspect : ∃ s ∈ Ioo 0 D, path s ∈ P.B
  left : ∀ s ∈ Icc 0 D, path s ∈ P.A → |read P.D (path s)/scale F e - 1| < F.δ/40
  right : ∀ s ∈ Icc 0 D, path s ∈ P.B →
    |read P.D (path s)/scale F (e + F.T e n) - 1| < F.δ/40

theorem Arc.positive (A : P.Arc F e n) : 0 < A.D := by
  obtain ⟨s,hs,_⟩ := A.inspect
  exact hs.1.trans hs.2

theorem separation (P : Chart) :
    ∃ b : ℝ, 0 < b ∧ ∀ (F : Constants K) e n (A : P.Arc F e n), b ≤ A.D := by
  obtain ⟨δ,hδ,hd⟩ := P.privateB.exists_thickenings P.finiteB P.success.compact.isClosed
  obtain ⟨M,hM⟩ := P.compact.exists_bound_of_continuousOn P.continuous.continuousOn
  let L := max M 1
  have hl : 0 < L := by unfold L; positivity
  refine ⟨δ/L,div_pos hδ hl,fun F e n A => ?_⟩
  obtain ⟨s,hs,hin⟩ := A.inspect
  have hsep : δ ≤ dist (A.path s) (A.path 0) := by
    apply le_of_not_gt
    intro h
    exact disjoint_left.mp hd (Metric.self_subset_thickening hδ _ hin)
      (Metric.mem_thickening_iff.mpr ⟨_,P.success.ray_mem A.first,h⟩)
  have hv : ‖A.path s - A.path 0‖ ≤ L * ‖s - 0‖ := by
    apply Convex.norm_image_sub_le_of_norm_derivWithin_le
      (fun x hx => (A.move x hx).differentiableWithinAt) _ (convex_Icc _ _)
      (left_mem_Icc.mpr A.positive.le) (Ioo_subset_Icc_self hs)
    intro x hx
    rw [(A.move x hx).derivWithin (uniqueDiffOn_Icc A.positive _ hx)]
    exact (hM _ (A.live _ hx)).trans (le_max_left ..)
  rw [dist_eq_norm] at hsep
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos hs.1] at hv
  exact (div_le_iff₀' hl).mpr ((hsep.trans hv).trans (mul_le_mul_of_nonneg_left hs.2.le hl.le))

end Chart
end Stability.Radial.Lift
