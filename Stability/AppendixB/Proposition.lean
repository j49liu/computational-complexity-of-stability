import Stability.AppendixB.Program
import Stability.Section02.Tests

/-! # Proposition B.1

The dimension in the Taylor decoder counts coordinates after the first
two. We prove hardness on the promised inputs and then forget the
promise to obtain the unrestricted lower bound. -/
noncomputable section
namespace Stability.Resonance
open Plane Pad Power Scalar Filter Topology

/-- Every point lies on a unique solution on the whole real time axis. -/
def CompleteFlow (F : Space 2 → Space 2) : Prop :=
  ∀ x, ∃! p : ℝ → Space 2, p 0 = x ∧ ∀ t, HasDerivAt p (F (p t)) t

def Promised (i : ℕ) : Prop :=
  ∃ F : Space 2 → Space 2, Accepts i F ∧ CompleteFlow F ∧ ∀ x, F x = 0 ↔ x = 0

namespace Compiler

theorem complete_flow (e : ℕ) : CompleteFlow (oscillator e) := by
  intro x
  obtain ⟨p,⟨hp,hd⟩,hu⟩ := complete (active e) (chart.symm x)
  refine ⟨chart ∘ p,⟨by simp [hp],?_⟩,?_⟩
  · intro t
    rw [Function.comp_apply,oscillator,chart.symm_apply_apply]
    exact chart.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hd t)
  · intro q hq
    have h : chart.symm ∘ q = p := by
      apply hu
      refine ⟨by simp [hq.1],?_⟩
      intro t
      have hdq := chart.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hq.2 t)
      simpa only [ContinuousLinearEquiv.coe_coe,oscillator,chart.symm_apply_apply,
        family,Function.comp_apply] using hdq
    rw [← h]
    funext t
    simp

theorem conjugate (e : ℕ) (p : ℂ × ℂ) : chart (family e p) = oscillator e (chart p) := by
  rw [oscillator,chart.symm_apply_apply]

theorem ls (e : ℕ) : ODE.LS (oscillator e) ↔ Index.FiniteSection e :=
  (Euler.Cube.conjugate_ls (conjugate e)).symm.trans (family_ls e)

/-- A nonzero first radius prevents convergence. The uniqueness argument
compares an arbitrary forward solution with the explicit global solution. -/
theorem not_las (e : ℕ) : ¬ ODE.LAS (oscillator e) := by
  rw [← Euler.Cube.conjugate_las (conjugate e)]
  rintro ⟨_,δ,hδ,h⟩
  let z : ℂ := ↑(δ/2)
  have hz : ‖z‖ = δ/2 := by
    rw [show z = ↑(δ/2) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  obtain ⟨q,hq,ht⟩ := h (z,0) (by
    rw [Prod.norm_def,hz,norm_zero]
    exact max_lt (by linarith) hδ)
  have hc := (name e).locallyLipschitz
  have hl : LocallyLipschitz (family e) := by
    have he : family e = chart.symm ∘ oscillator e ∘ chart := by
      funext p
      simp [oscillator]
    rw [he]
    exact chart.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz.comp
      (hc.comp chart.toContinuousLinearMap.lipschitzWith.locallyLipschitz)
  let p := fun t => (driver z t,response (coefficients (active e)) z 0 t)
  have hp : ODE.Solves (family e) (z,0) p :=
    ⟨initial _ _ _,fun t _ => (solves (majorant _ z) 0 t).hasDerivWithinAt⟩
  have hg : Tendsto (fun _ : ℝ => ‖z‖) atTop (𝓝 ‖(0:ℂ)‖) := by
    apply ht.fst_nhds.norm.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t htime
    rw [hq.unique hp hl htime]
    exact norm_driver z t
  have hn : ‖z‖ = ‖(0:ℂ)‖ := tendsto_nhds_unique tendsto_const_nhds hg
  rw [hz,norm_zero] at hn
  linarith

end Compiler

/-- Both outcomes of the finiteness test have valid Taylor names,
a unique equilibrium and a complete flow. -/
theorem compiler_reduction :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ e, Promised (f e) ∧
      (Taylor.Holds (n := 2) ODE.LS (f e) ↔ Index.FiniteSection e) := by
  obtain ⟨f,hf,ha⟩ := Compiler.compile
  refine ⟨f,hf,fun e => ⟨⟨_,ha e,Compiler.complete_flow e,Compiler.zero e⟩,?_⟩⟩
  exact (Taylor.holds_iff (ha e) ODE.LS).trans (Compiler.ls e)

/-- Proposition B.1 for four-dimensional entire Taylor programs. -/
theorem four_hard :
    Hard SigmaTwo Promised (Taylor.Holds (n := 2) ODE.LS) := by
  obtain ⟨f,hf,h⟩ := compiler_reduction
  intro Q hQ
  obtain ⟨g,hg,he⟩ := Index.finite_complete.2 Q hQ
  exact ⟨f ∘ g,hf.to_comp.comp hg,fun e => ⟨(h _).1,(he e).trans (h _).2.symm⟩⟩

theorem four_hard_unrestricted :
    Hard SigmaTwo (Domain 2) (Taylor.Holds (n := 2) ODE.LS) := by
  intro Q hQ
  obtain ⟨f,hf,h⟩ := four_hard Q hQ
  refine ⟨f,hf,fun e => ⟨?_,(h e).2⟩⟩
  obtain ⟨_,ha,_⟩ := (h e).1
  exact ⟨_,ha⟩

end Stability.Resonance
