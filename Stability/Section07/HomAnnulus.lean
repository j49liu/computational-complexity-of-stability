import Stability.Section07.HomOrbit
import Stability.Section07.HomOscillation

/-! Consequences of the angular equations and the static inspection
test for every direction. No finiteness assumption is needed for
completeness or for the individual annuli. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {v B : ℝ → ℝ}
open Plane Stability.Uniform Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {x y : ℝ → E} {w : E →L[ℝ] ℝ} {k : ℕ} {K : ℝ}

structure Angular (m : Marker o) (e : ℕ) (F : E → E) (k : ℕ) (K : ℝ) : Prop where
  positive : 0 < K
  lip : LocallyLipschitz F
  hom : Homogeneous (k+1) F
  paths : ∀ u, u ≠ 0 → ∃ y B, Orbit F K u y B ∧
    ((∀ t, B t = B 0) ∨ ∃ γ v, Moving m e γ v B)

namespace Angular
variable (h : Angular m e F k K)
include h

theorem zero : F 0 = 0 := by simpa using h.hom 0 0

theorem annuli : CompleteAnnuli F := by
  intro u
  by_cases hu : u = 0
  · subst u
    exact ⟨fun _ => 0,⟨rfl,fun t => by rw [h.zero]; exact hasDerivAt_const _ _⟩,fun hn => (hn rfl).elim⟩
  obtain ⟨y,B,p,hp⟩ := h.paths u hu
  obtain ⟨C,hC⟩ : ∃ C, ∀ t, |B t - B 0| ≤ C := by
    rcases hp with hb|⟨γ,v,hv⟩
    · exact ⟨0,fun t => by rw [hb t,sub_self,abs_zero]⟩
    obtain ⟨C,hC⟩ := hv.bounded
    exact ⟨C,hC 0⟩
  obtain ⟨z,hz,hp⟩ := p.physical h.hom hC
  refine ⟨z,hz,fun _ =>
    ⟨exp (B 0-C)*K,exp (C+B 0),mul_pos (exp_pos _) h.positive,fun s => ?_⟩⟩
  obtain ⟨t,ht⟩ := hp s
  rw [ht,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  have he := abs_le.mp (hC t)
  constructor
  · exact mul_le_mul (exp_le_exp.mpr (by linarith)) (p.lower t) h.positive.le (exp_pos _).le
  exact (mul_le_of_le_one_right (exp_pos _).le (p.upper t)).trans (exp_le_exp.mpr (by linarith))

theorem amplification (he : Set.Finite {j | Rates.Universal.U e j}) :
    ∃ M, TwoSidedBound F M := by
  obtain ⟨C,hC⟩ := (m.bounded_iff e).mpr he
  let L := max C (2*π)
  refine ⟨exp L / K,fun u => ?_⟩
  by_cases hu : u = 0
  · subst u
    exact ⟨fun _ => 0,⟨rfl,fun t => by rw [h.zero]; exact hasDerivAt_const _ _⟩,fun _ => by simp⟩
  obtain ⟨y,B,p,hp⟩ := h.paths u hu
  have hb (t) : |B t-B 0| ≤ L := by
    rcases hp with hs|⟨γ,v,hv⟩
    · rw [hs t,sub_self,abs_zero]
      exact le_max_of_le_right (by positivity)
    exact hv.uniform hC 0 t
  obtain ⟨z,hz,hp⟩ := p.physical h.hom hb
  refine ⟨z,hz,fun s => ?_⟩
  obtain ⟨t,ht⟩ := hp s
  rw [ht,← p.start,norm_smul,norm_smul,Real.norm_of_nonneg (exp_pos _).le,
    Real.norm_of_nonneg (exp_pos _).le]
  have hk := h.positive
  calc
    _ ≤ exp (B t) := mul_le_of_le_one_right (exp_pos _).le (p.upper _)
    _ ≤ exp (L + B 0) := exp_le_exp.mpr (by linarith [(abs_le.mp (hb t)).2])
    _ = exp L / K * (exp (B 0) * K) := by rw [exp_add]; field_simp
    _ ≤ _ := by gcongr; exact p.lower 0

end Angular

end Stability.Homogeneous

