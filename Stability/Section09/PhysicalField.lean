import Stability.Section09.Layers
import Stability.Section09.PhysicalModel
import Stability.Section10.DegreeSink

/-! # The physical equation, zero first jet and global dynamical conclusions -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

theorem homogeneous_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (hd : 2 ≤ d) {f : E → E} (hf : ContDiff ℝ 1 f) (h : Homogeneous d f) :
    HasFDerivAt (𝕜 := ℝ) f 0 0 := by
  have H := (hf.differentiable one_ne_zero 0).hasFDerivAt
  suffices fderiv ℝ f 0 = 0 by rwa [this] at H
  apply ContinuousLinearMap.ext
  intro x
  have hp : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have he : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • x) := by simpa using H
  have hi := he.comp_hasDerivAt (0:ℝ) hp
  have hh := ((hasDerivAt_id' (0:ℝ)).pow d).smul_const (f x)
  unfold Homogeneous at h
  simp only [Function.comp_def,h] at hi
  simp only [zero_pow (by omega : d - 1 ≠ 0),mul_zero,zero_mul,zero_smul] at hh
  exact hi.unique hh

namespace Rotor
open Plane DegreePad

theorem highest_at {v : Point N H} (hv : size v = 5) (r : ℝ) (m : ℕ) :
    highest m (r • v) = r^(2*m+1) • (-(r^2)^2 • v) := by
  rw [highest,V_smul,V,hv,div_self (by norm_num : (5:ℝ) ≠ 0),mul_one,pow_add,← pow_mul,
    pow_succ,smul_smul,smul_smul]
  congr 1
  ring

variable (A : Rotor N H)

theorem physical_eval (m : ℕ) (e b : ℝ) (r : ℝ) (hr : 0 < r) (v : Point N H)
    (hv : size v = 5) :
    A.physical m e b (r • v) =
      r^(2*m+1) • (A.B e b v + A.radial v (r^2) • v) := by
  rw [physical,low,mid,lift_sphere ⟨m,rfl⟩ A.bottom_odd e b hv r hr,
    lift_sphere ⟨m,rfl⟩ A.middle_odd e b hv r hr,highest_at hv,V_smul,V,hv,
    div_self (by norm_num : (5:ℝ) ≠ 0),mul_one,bottom,middle,radial]
  module

theorem vanishes (m : ℕ) (e b : ℝ) : A.physical m e b 0 = 0 := by
  simp [physical,low,mid,highest,lift_zero (show Odd (2*m+1) from ⟨m,rfl⟩)]

variable {A : Rotor N H} {m : ℕ}

theorem Degree.jet (h : A.Degree m) (e b : ℝ) :
    HasFDerivAt (𝕜 := ℝ) (A.physical m e b) 0 0 := by
  have hm := h.pos
  have h₁ := homogeneous_deriv (d := 2*m+1) (by omega)
    (slice_smooth h.low e b) (A.low_scale _ _ _)
  have h₂ := homogeneous_deriv (d := 2*m+3) (by omega)
    (slice_smooth h.mid e b) (A.mid_scale _ _ _)
  have h₃ := homogeneous_deriv (d := 2*m+5) (by omega)
    ((highest_form (N := N) (H := H) m).contDiff) (highest_scale _)
  simpa only [add_zero] using! (h₁.fun_add h₂).fun_add h₃

theorem Degree.shell (h : A.Degree m) (e : ℕ) :
    A.Shell e m (A.physical m e (A.core.β e)) :=
  ⟨(slice_smooth h.physical _ _).locallyLipschitz,A.vanishes _ _ _,A.physical_eval _ _ _⟩

theorem Shell.uniform {F : Point N H → Point N H} {e : ℕ} (h : A.Shell e m F)
    {C : ℝ} (hc : A.Bound C) : Uniform F := by
  intro M
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : Point N H) M).exists_bound_of_continuousOn
    V_cont.continuousOn
  refine ⟨Real.sqrt (5*(4*C^2*L)),fun x hx => ⟨h.complete hc x,fun γ hγ t ht => ?_⟩⟩
  have h₁ : V x ≤ L := (le_abs_self _).trans (hL x (by simpa using hx))
  exact Real.le_sqrt_of_sq_le ((V_norm _).trans
    (mul_le_mul_of_nonneg_left (((h.model hc).gain hγ t ht).trans
      (mul_le_mul_of_nonneg_left h₁ (by positivity))) (by norm_num)))

theorem Degree.conclusions (h : A.Degree m) (e : ℕ) :
    let F := A.physical m e (A.core.β e)
    Uniform F ∧ Trivial F ∧ ODE.LS F ∧
    (ODE.LAS F ↔ Index.Cofinite e) ∧ (ODE.GAS F ↔ Index.Total e) := by
  obtain ⟨C,hC⟩ := A.bound
  have hs := h.shell e
  have hm := hs.model hC
  exact ⟨hs.uniform hC,hs.no_returns hC,hm.stable,hm.las,hm.gas⟩

end Rotor

end Angular
end Stability.Reward
