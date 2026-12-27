import Stability.AppendixB.FiveFlowComplete
import Stability.AppendixB.FiveIntervalProgram
import Stability.AppendixB.FiveCriterion
import Stability.AppendixB.FiveProgramDimensions

/-! Discharge the hypotheses of the stability criterion for the coded
oscillator. The integral estimate uses the actual phases of its solutions. -/
noncomputable section
namespace Stability.Five.Program
open Plane Pad Power Euler Scalar Rates Real Set Filter Topology

theorem prepared {k e : ℕ} {x : Point} {γ : ℝ → Point}
    (h : ODE.Solves (field k e) x γ) : Prepared k e 16 x γ := by
  refine ⟨fun t ht => ?_,fun hz t ht => ?_,fun hr hr' hu _ => ?_⟩
  · rw [Prod.norm_def,Prod.norm_def,radius h ht]
    exact max_le_max le_rfl (radius_le h ht)
  · exact constant_axis h (mul_eq_zero.mpr hz) ht
  · refine ⟨fun n => cos (initialAngle x n),fun h₁ h₂ n => ?_,fun N hN => ?_⟩
    · have hz : Complex.arg x.1.1 = 0 :=
        (congrArg Complex.arg h₁).trans (Complex.arg_ofReal_of_nonneg (norm_nonneg _))
      have hw : Complex.arg x.1.2 = 0 :=
        (congrArg Complex.arg h₂).trans (Complex.arg_ofReal_of_nonneg (norm_nonneg _))
      simp [initialAngle,hz,hw]
    · exact program_interval hu hr hr' h.2.continuousOn.snd (output_deriv h) hN

theorem stability_iff (k e : ℕ) : ODE.LS (field k e) ↔ FiniteRows e :=
  ⟨finite_of_stable (C := 16) (fun _ _ h => prepared h),
    stable_of_prepared (C := 16) (by norm_num) (forward_complete k e)
      (fun _ _ h => prepared h)⟩

theorem fixed_jet_classification (k n : ℕ) (hn : 3 ≤ n) :
    (∃ G : Space n → Space n, CompleteOn PiThree (FixedJet k G)
      (Taylor.Holds (n := n) ODE.LS)) ∧
    CompleteOn PiThree (Domain n) (Taylor.Holds (n := n) ODE.LS) :=
  classifications k n hn (forward_complete k) (stability_iff k)


theorem sample_phase (N n : ℕ) : initialAngle (sample N) n = 0 :=
  phase_real (Real.sqrt_nonneg _) (by positivity) 0 n

theorem basin_radius {k e : ℕ} {x : Point} (h : ODE.Basin (field k e) x) :
    ‖x.1.1‖ = 0 := by
  obtain ⟨γ,hγ,hlim⟩ := h
  have h : Tendsto (fun t => ‖(γ t).1.1‖) atTop (𝓝 0) := by
    simpa using hlim.fst_nhds.fst_nhds.norm
  have hc : Tendsto (fun _ : ℝ => ‖x.1.1‖) atTop (𝓝 0) :=
    h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun _ ht => radius hγ ht))
  exact tendsto_nhds_unique tendsto_const_nhds hc

theorem not_locally_attractive (k e : ℕ) : ¬ ODE.LAS (field k e) := by
  rintro ⟨_,δ,hδ,hb⟩
  let x : Point := (((δ/2:ℝ),0),0)
  have h : ‖x.1.1‖ = δ/2 := by
    simp [x,Complex.norm_real,Real.norm_eq_abs,hδ.le]
  have hx : ‖x‖ < δ := by
    rw [Prod.norm_def,Prod.norm_def,h]
    simp only [x,norm_zero,max_lt_iff]
    exact ⟨⟨half_lt_self hδ,hδ⟩,hδ⟩
  exact (half_pos hδ).ne' (h.symm.trans (basin_radius (hb x hx)))

end Stability.Five.Program
