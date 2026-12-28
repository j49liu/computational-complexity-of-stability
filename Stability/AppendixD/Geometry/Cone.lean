import Stability.AppendixD.Geometry.Basic
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # The cone of equal radii has Lebesgue measure zero -/
noncomputable section
namespace Stability.Isolation.Geometry
open Plane Pad Power MeasureTheory Set

theorem volume_haar (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Space n)) :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin 2 → ℝ))
    (volume : Measure (Fin n → ℝ))

private theorem ae_square (a b : ℝ) : ∀ᵐ t : ℝ, (a+t)^2 ≠ b := by
  rw [ae_iff]
  apply measure_mono_null (t := {Real.sqrt b - a,-Real.sqrt b - a})
    _ ((Set.finite_singleton _).insert _ |>.measure_zero volume)
  intro t ht
  have he : (a+t)^2 = b := not_not.mp ht
  have hb : 0 ≤ b := he ▸ sq_nonneg _
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (Real.sq_sqrt hb).symm) with h|h
  · left; linarith
  · right; exact mem_singleton_iff.mpr (by linarith)

/-- Along every affine line parallel to the first real coordinate, at most
two points lie on the cone. -/
theorem ae_unequal : ∀ᵐ x : State, Z x ≠ W x := by
  have := volume_haar 2
  let v : State := (![1,0],0)
  let L := LinearMap.toSpanSingleton ℝ State v
  apply ae_mem_of_ae_add_linearMap_mem L volume volume
    (s := {x | Z x ≠ W x}) (isClosed_eq continuous_Z continuous_W).measurableSet.compl
  intro x
  filter_upwards [ae_square (x.1 0) (W x - x.1 1 ^ 2)] with t ht
  change Z (x + t • v) ≠ W (x + t • v)
  simp [Z,W,v] at ht ⊢
  exact fun h => ht (by linarith)

theorem ae_interior {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x : State, (Z x = 0 ∨ W x = 0) ∨ (0 < s c x ∧ s c x < c) := by
  filter_upwards [ae_unequal] with x hx
  by_cases he : Z x = 0 ∨ W x = 0
  · exact .inl he
  push Not at he
  exact .inr ⟨s_pos hc hx,s_lt hc ((Z_nonneg x).lt_of_ne he.1.symm)
    ((W_nonneg x).lt_of_ne he.2.symm)⟩

end Stability.Isolation.Geometry
