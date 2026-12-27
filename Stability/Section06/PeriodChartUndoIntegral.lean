import Stability.Section06.PeriodChartUndoPath
import Stability.Section05.PeriodVariation

/-! # The endpoint map for a family of short connectors

At a motionless connector the matrix coefficient vanishes. The
integral equation for the fundamental matrix then has the identity
as its linear operator. Inversion near the identity gives the joint
parameter derivative without choosing a derivative for any solution. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Undo
open Set Filter Topology Picard MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def extend (f : C(I,F)) (t : ℝ) := f (projIcc 0 1 zero_le_one t)

omit [NormedSpace ℝ F] in
theorem extend_cont (f : C(I,F)) : Continuous (extend f) :=
  f.continuous.comp continuous_projIcc

def primitive (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : C(I,F) →L[ℝ] C(I,F) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun t => ∫ r in (0:ℝ)..(t:ℝ), extend f r,
        (intervalIntegral.continuous_primitive (extend_cont f).intervalIntegrable 0).comp
          continuous_subtype_val⟩
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add ((extend_cont f).intervalIntegrable _ _)
          ((extend_cont g).intervalIntegrable _ _)
      map_smul' := by
        intro r f
        ext t
        exact intervalIntegral.integral_smul r (extend f) } 1 (by
    intro f
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖∫ r in (0:ℝ)..(t:ℝ), extend f r‖ ≤ ‖f‖
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=‖f‖) (fun _ _ => f.norm_coe_le_norm _)).trans ?_
    rw [sub_zero,abs_of_nonneg t.property.1]
    exact mul_le_of_le_one_right (norm_nonneg _) t.property.2)

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

local notation "Paths" => C(I,R)

def operator (A : Paths) : Paths →L[ℝ] Paths :=
  1 - (primitive R).comp (ContinuousLinearMap.mul ℝ Paths A)

omit [CompleteSpace R] in
theorem operator_smooth : ContDiff ℝ 1 (operator (R:=R)) := by
  unfold operator
  exact contDiff_const.sub (contDiff_const.clm_comp (ContinuousLinearMap.contDiff
    (𝕜:=ℝ) (E:=Paths) (F:=Paths →L[ℝ] Paths) (ContinuousLinearMap.mul ℝ Paths)))

omit [CompleteSpace R] in
theorem operator_zero : operator (R:=R) 0 = 1 := by
  simp only [operator,map_zero,ContinuousLinearMap.comp_zero]
  exact sub_zero (1 : Paths →L[ℝ] Paths)

theorem integral_eq {A V : ℝ → R} (ha : ContinuousOn A I) (hv : Parallel A V) :
    operator (path A) (path V) = 1 := by
  have hc : ContinuousOn V I := HasDerivAt.continuousOn hv.2
  ext t : 1
  let f := extend (path A * path V)
  have hd (r) (hr : r ∈ uIcc (0:ℝ) (t:ℝ)) : HasDerivAt V (f r) r := by
    rw [uIcc_of_le t.property.1] at hr
    have hm : r ∈ I := ⟨hr.1,hr.2.trans t.property.2⟩
    simp only [f,extend,projIcc_of_mem zero_le_one hm,ContinuousMap.mul_apply,
      path_apply ha,path_apply hc]
    exact hv.2 _ hm
  change path V t - (∫ r in (0:ℝ)..(t:ℝ), f r) = 1
  rw [path_apply hc,intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((extend_cont _).intervalIntegrable _ _),hv.1,sub_sub_cancel]

theorem solve {A V : ℝ → R} (ha : ContinuousOn A I) (hv : Parallel A V)
    (hu : IsUnit (operator (path A))) :
    V 1 = Ring.inverse (operator (path A)) (1 : Paths)
      ⟨1,right_mem_Icc.mpr zero_le_one⟩ := by
  have he : Ring.inverse (operator (path A)) 1 = path V := by
    rw [← integral_eq ha hv,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hu]
    rfl
  rw [he,path_apply (HasDerivAt.continuousOn hv.2)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem endpoint {A : E × ℝ → R} {V : E → ℝ → R} {x : E}
    (ha : Good A x) (hz : ∀ t ∈ I, A (x,t) = 0)
    (hv : ∀ᶠ y in 𝓝 x, Parallel (fun t => A (y,t)) (V y)) :
    ContDiffAt ℝ 1 (fun y => V y 1) x := by
  let B := fun y => operator (path fun t => A (y,t))
  have hb : ContDiffAt ℝ 1 B x :=
    (operator_smooth (R:=R)).contDiffAt.comp x ha.smooth
  have he : B x = 1 := by
    have hp : path (fun t => A (x,t)) = 0 := by
      ext t
      rw [path_apply ha.cont]
      exact hz _ t.property
    exact (congrArg operator hp).trans operator_zero
  have hi : ContDiffAt ℝ 1 Ring.inverse (B x) := by
    rw [he]
    exact contDiffAt_ringInverse ℝ (R:=Paths →L[ℝ] Paths) (1 : (Paths →L[ℝ] Paths)ˣ)
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (B y) := by
    exact hb.continuousAt.eventually ((Units.isOpen (R:=Paths →L[ℝ] Paths)).eventually_mem
      (show IsUnit (B x) from he.symm ▸ isUnit_one))
  have hh : ContDiffAt ℝ 1 (fun y => Ring.inverse (B y) (1 : Paths)) x :=
    (hi.comp x hb).clm_apply contDiffAt_const
  let ev : Paths →L[ℝ] R := ContinuousMap.evalCLM ℝ ⟨1,right_mem_Icc.mpr zero_le_one⟩
  apply (ev.contDiff.contDiffAt.comp x hh).congr_of_eventuallyEq
  filter_upwards [ha.near,hv,hu] with y hy hV hU
  exact solve hy.cont hV hU

end Stability.Period.Routing.Chart.Undo
