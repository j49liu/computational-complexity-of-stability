import Stability.AppendixC.SlitAttraction
import Stability.AppendixC.SlitJet
import Stability.AppendixC.ReturnUpper
import Stability.AppendixB.FiveProgramDimensions
import Stability.AppendixC.SlitPadding

/-! # Real coordinates for the five-dimensional construction

The chart records the real and imaginary parts of both complex entries
and the scalar entry. Its Euclidean radius is exactly the square root of
the physical energy. The stability tests and the periodic-orbit promise
are invariant under the same linear change of variables. -/

noncomputable section
namespace Stability.Slit.Space
open Plane Euler Pad Power Set Filter Topology
open scoped ContDiff

abbrev R5 := Plane.Pad.Power.Space 3

def chart : E ≃L[ℝ] R5 :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℂ ℂ ℝ).symm.trans Five.Program.chart

def realField (C : ℝ) (F : ℂ → ℂ) (x : R5) : R5 :=
  chart (field C F (chart.symm x))

theorem chart_field (C : ℝ) (F : ℂ → ℂ) (x : E) :
    chart (field C F x) = realField C F (chart x) := by
  rw [realField,chart.symm_apply_apply]

theorem chart_inverse (C : ℝ) (F : ℂ → ℂ) (x : R5) :
    chart.symm (realField C F x) = field C F (chart.symm x) :=
  chart.symm_apply_apply _

theorem chart_radius (x : E) : Stability.radius (chart x)^2 = energy x := by
  rw [PowerPadding.radius_split,PowerPadding.radius_formula]
  rw [Fin.sum_univ_two]
  change x.1.re ^ 2 + (x.1.im ^ 2 + (x.2.1.re ^ 2 + x.2.1.im ^ 2)) + x.2.2 ^ 2 =
    ‖x.1‖^2 + (‖x.2.1‖^2 + x.2.2^2)
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  ring

theorem chart_energy (y : R5) : energy (chart.symm y) = Stability.radius y ^ 2 := by
  rw [← chart_radius,chart.apply_symm_apply]

variable {C K : ℝ} {F : ℂ → ℂ}

theorem real_growth (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) {x : R5} {γ : ℝ → R5}
    (hγ : ODE.Solves (realField C F) x γ) {t : ℝ} (ht : 0 ≤ t) :
    Stability.radius (γ t) ≤ K * Stability.radius x := by
  have h := growth hk hc hu hf (PowerPadding.change_coordinates (chart_inverse C F) hγ) ht
  rw [Function.comp_apply,chart_energy,chart_energy,← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg (by linarith) (PowerPadding.rad_nonneg _))

theorem real_zero (C : ℝ) (F : ℂ → ℂ) : realField C F 0 = 0 := by
  simp [realField,field_zero]

theorem real_equilibrium (C : ℝ) (F : ℂ → ℂ) (x : R5) (hx : realField C F x = 0) :
    x = 0 := by
  rw [realField,EmbeddingLike.map_eq_zero_iff] at hx
  exact EmbeddingLike.map_eq_zero_iff.mp (equilibrium hx)

theorem real_ls (C : ℝ) (F : ℂ → ℂ) :
    ODE.LS (realField C F) ↔ ODE.LS (field C F) :=
  (Cube.conjugate_ls (chart_field C F)).symm

theorem real_las (C : ℝ) (F : ℂ → ℂ) :
    ODE.LAS (realField C F) ↔ ODE.LAS (field C F) :=
  (Cube.conjugate_las (chart_field C F)).symm

theorem real_gas (C : ℝ) (F : ℂ → ℂ) :
    ODE.GAS (realField C F) ↔ ODE.GAS (field C F) :=
  (Cube.conjugate_gas (chart_field C F)).symm

theorem real_promised (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : Period.Promised (realField C F) := by
  refine ⟨(real_ls C F).mpr (stable hk hc hu hf),?_,real_equilibrium C F⟩
  intro x
  obtain ⟨γ,hγ⟩ := forward hk hc hu hf (chart.symm x)
  exact ⟨_,by simpa only [chart.apply_symm_apply] using!
    PowerPadding.change_coordinates (chart_field C F) hγ⟩

theorem real_smooth (C : ℝ) (hf : Differentiable ℂ F) :
    ContDiff ℝ ∞ (realField C F) :=
  chart.contDiff.comp ((field_smooth C hf ∞).comp chart.symm.contDiff)

theorem real_jet (C : ℝ) {a : ℕ → ℚ} {k : ℕ}
    (hs : ∀ z, HasSum (fun m => (a m : ℂ) * z^m) (F z))
    (hz : ∀ i ≤ k, a i = 0) :
    ∀ i ≤ k, iteratedFDeriv ℝ i (realField C F) 0 =
      iteratedFDeriv ℝ i (realField C (fun _ => 0)) 0 := by
  have hf : ContDiff ℝ ∞ F :=
    (series_jet hs (k := k) (fun i hi => by simp [hz i hi])).1
  have h : ContDiff ℝ ∞ (field C F) := by
    rw [field_eq_cleared]
    exact cleared_contDiff C hf
  have h' : ContDiff ℝ ∞ (field C (fun _ => 0)) :=
    field_smooth C (differentiable_const 0) ∞
  let L := chart.symm.toContinuousLinearMap
  intro i hi
  change iteratedFDeriv ℝ i (chart ∘ field C F ∘ L) 0 =
    iteratedFDeriv ℝ i (chart ∘ field C (fun _ => 0) ∘ L) 0
  rw [chart.iteratedFDeriv_comp_left,chart.iteratedFDeriv_comp_left,
    L.iteratedFDeriv_comp_right h _ (by simp),L.iteratedFDeriv_comp_right h' _ (by simp),
    map_zero,field_jet C hs hz i hi]


/-- Both presentations have the same promises, even before imposing
the parameter inequalities for the radial growth bound. -/
theorem real_promised_iff (C : ℝ) (F : ℂ → ℂ) :
    Period.Promised (realField C F) ↔ Period.Promised (field C F) := by
  constructor
  · rintro ⟨hs,hf,_⟩
    refine ⟨(real_ls C F).mp hs,?_,fun _ h => equilibrium h⟩
    intro x
    obtain ⟨γ,hγ⟩ := hf (chart x)
    exact ⟨_,PowerPadding.pull_solution (chart_field C F) hγ⟩
  rintro ⟨hs,hf,_⟩
  refine ⟨(real_ls C F).mpr hs,?_,real_equilibrium C F⟩
  intro x
  obtain ⟨γ,hγ⟩ := hf (chart.symm x)
  exact ⟨_,by simpa only [chart.apply_symm_apply] using!
    PowerPadding.change_coordinates (chart_field C F) hγ⟩

/-- Physical paths cannot be constant on the interior of a period.
The unique equilibrium is excluded by their strictly positive energy. -/
theorem changes {X : Path} (hX : Physical C F X) {d : ℝ} (hd : 0 < d) :
    ∃ u ∈ Ioo 0 d, pack X u ≠ pack X 0 := by
  by_contra! hn
  have hm : d/2 ∈ Ioo (0:ℝ) d := ⟨half_pos hd,half_lt_self hd⟩
  have he : pack X =ᶠ[𝓝 (d/2)] fun _ => pack X 0 := by
    filter_upwards [Ioo_mem_nhds hm.1 hm.2] with t ht using hn _ ht
  have hh : HasDerivAt (pack X) (field C F (pack X (d/2))) (d/2) :=
    (hX.z _ hm.1.le).prodMk ((hX.Y _ hm.1.le).prodMk (hX.T _ hm.1.le))
  have hz := equilibrium (hh.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq he))
  exact (pos.mp (show 0 < energy (pack X (d/2)) from hX.pos _ hm.1.le)) hz

theorem field_free (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : Period.Free (field C F) ↔ NoPeriodicNear C F := by
  constructor
  · rintro ⟨r,hr,hn⟩
    refine ⟨r^2,by positivity,fun X d hX hd hb hrep => hn
      ⟨pack X,d,solves hX,hd,changes hX hd,?_⟩⟩
    intro t ht
    obtain ⟨hz,hy,hT⟩ := hrep t ht
    have h : ‖pack X t‖^2 < r^2 := lt_of_le_of_lt (norm_bounds _).1 (hb t ht)
    exact ⟨Prod.ext hz (Prod.ext hy hT),lt_of_pow_lt_pow_left₀ 2 hr.le h⟩
  rintro ⟨r,hr,hn⟩
  refine ⟨Real.sqrt (r/3),by positivity,?_⟩
  rintro ⟨γ,d,hγ,hd,⟨u,hu',hne⟩,hb⟩
  have hl := (field_contDiff C hf).locallyLipschitz
  have hx : γ 0 ≠ 0 := by
    intro hx
    rw [hx] at hγ
    exact hne ((hγ.unique (origin C F) hl hu'.1.le).trans hx.symm)
  obtain ⟨X,hX,he,_⟩ := start hk hc hu hf hx
  have hsol : ODE.Solves (field C F) (γ 0) (pack X) := he ▸ solves hX
  have heq (t : ℝ) (ht : 0 ≤ t) : pack X t = γ t := hsol.unique hγ hl ht
  refine hn X d hX hd ?_ ?_
  · intro t ht
    have hs : X.s t ≤ 3*‖pack X t‖^2 := (norm_bounds (pack X t)).2
    rw [heq t ht] at hs
    linarith [(Real.lt_sqrt (norm_nonneg _)).mp (hb t ht).2]
  intro t ht
  have h : pack X (t+d) = pack X t := by
    rw [heq _ (add_nonneg ht hd.le),heq _ ht,(hb _ ht).1]
  exact ⟨congrArg Prod.fst h,congrArg (fun x : E => x.2.1) h,
    congrArg (fun x : E => x.2.2) h⟩


theorem real_free (C : ℝ) (F : ℂ → ℂ) :
    Period.Free (realField C F) ↔ Period.Free (field C F) :=
  (free_conjugate (chart_field C F)).symm

theorem real_free_iff (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : Period.Free (realField C F) ↔ NoPeriodicNear C F :=
  (real_free C F).trans (field_free hk hc hu hf)

theorem real_las_iff (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : ODE.LAS (realField C F) ↔ DecayNear C F :=
  (real_las C F).trans (local_iff hk hc hu hf)

theorem real_gas_iff (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : ODE.GAS (realField C F) ↔
      ∀ X : Path, Physical C F X → Tendsto X.s atTop (𝓝 0) :=
  (real_gas C F).trans (global_iff hk hc hu hf)

end Stability.Slit.Space

