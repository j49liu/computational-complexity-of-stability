import Stability.AppendixD.Geometry.Dynamics
import Stability.Section07.HomExtend

/-! # The dynamical promises under odd-power padding -/
noncomputable section
namespace Stability.Isolation
open Plane Pad Power Set Filter Topology MeasureTheory PowerPadding

variable {n d : ℕ} {F : Space n → Space n}

theorem BoundedSolutions.odd (h : BoundedSolutions F) (hd : Odd d) :
    BoundedSolutions (lift d F) := by
  intro x
  let e := Padding.split n
  obtain ⟨hs,B,hb⟩ := h (e x).1
  refine ⟨solves hd hs,‖e.symm.toContinuousLinearMap‖ * max B ‖(e x).2‖,fun γ hγ t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := OddFlow.project_eq hd (change_coordinates (conjugacy d F) hγ)
  have ha : ‖(e (γ t)).1‖ ≤ B := hb _ h₁ t ht
  have hdec : (e (γ t)).2 = OddFlow.decay d (e x).2 t := h₂ t ht
  have he : ‖e (γ t)‖ ≤ max B ‖(e x).2‖ := by
    rw [Prod.norm_def,hdec]
    exact max_le_max ha (OddFlow.decay_small hd _ ht)
  have hr : ‖γ t‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e (γ t)‖ := by
    simpa using e.symm.toContinuousLinearMap.le_opNorm (e (γ t))
  exact hr.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))

/-- Projection along the new coordinate is surjective linear. Null sets
pull back to null sets without requiring a measurability hypothesis on
the basin. -/
theorem ae_basin_odd (h : ∀ᵐ x, ODE.Basin F x) (hd : Odd d) :
    ∀ᵐ x, ODE.Basin (lift d F) x := by
  have := Geometry.volume_haar n
  have := Geometry.volume_haar (n+1)
  let e := Padding.split n
  let L := (LinearMap.fst ℝ (Space n) (Extra 1)).comp e.toLinearEquiv.toLinearMap
  have hs : Function.Surjective L := by
    intro x
    refine ⟨e.symm (x,0),?_⟩
    change (e (e.symm (x,0))).1 = x
    simp
  obtain ⟨c,_,hc⟩ := L.exists_map_addHaar_eq_smul_addHaar volume volume hs
  have hp : Measure.QuasiMeasurePreserving L volume volume :=
    ⟨L.continuous_of_finiteDimensional.measurable,by rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [hp.ae h] with x hx
  obtain ⟨γ,hγ,ht⟩ := (OddFlow.basin hd F (e x)).mpr hx
  refine ⟨_,pull_solution (conjugacy d F) hγ,?_⟩
  simpa using (e.symm.continuous.tendsto 0).comp ht

theorem PeriodicNear.odd (h : PeriodicNear F) (hd : Odd d) : PeriodicNear (lift d F) := by
  intro ε hε
  let e := Padding.split n
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp (e.symm.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨γ,hγ,⟨T,hT,hp⟩,⟨t,ht⟩,hn⟩ := h δ hδ
  let z (u : ℝ) : Space n × Extra 1 := (γ u,0)
  have hz (u : ℝ) : HasDerivAt z (OddFlow.field d F (z u)) u := by
    have he : (fun j : Fin 1 => -((0 : Extra 1) j ^ d)) = 0 := by
      funext j
      simp [zero_pow hd.pos.ne']
    exact (hγ u).prodMk ((hasDerivAt_const u (0 : Extra 1)).congr_deriv he.symm)
  refine ⟨e.symm ∘ z,fun u => ?_,⟨T,hT,fun u => ?_⟩,⟨t,fun he => ht ?_⟩,fun u => ?_⟩
  · have he : lift d F (e.symm (z u)) = e.symm (OddFlow.field d F (z u)) := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact (conjugacy d F (e.symm (z u))).trans (by rw [show Padding.split n = e from rfl,
        e.apply_symm_apply])
    rw [Function.comp_apply,he]
    exact e.symm.hasFDerivAt.comp_hasDerivAt u (hz u)
  · simp [z,hp u]
  · exact congrArg Prod.fst (e.symm.injective he)
  · have hu : ‖z u‖ < δ := by
      rw [Prod.norm_def]
      exact max_lt (hn u) (by simpa [z])
    simpa using hb (x := z u) (by simpa using hu)

end Stability.Isolation
