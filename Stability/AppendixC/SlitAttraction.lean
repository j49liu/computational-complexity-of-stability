import Stability.AppendixC.SlitStability
import Stability.AppendixC.SlitNeighborhood

/-! Equivalence of the trajectory and basin formulations of attraction. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space
open Plane
variable {C K : ℝ} {F : ℂ → ℂ} {x : E} {X : Path}


theorem local_iff (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : ODE.LAS (field C F) ↔ DecayNear C F := by
  constructor
  · rintro ⟨_,δ,hδ,hb⟩
    refine ⟨δ^2,by positivity,fun X hX h₀ => (basin_iff hf hX).mp (hb _ ?_)⟩
    have hle : ‖pack X 0‖^2 ≤ X.s 0 := (norm_bounds _).1
    nlinarith
  rintro ⟨r,hr,hd⟩
  refine ⟨stable hk hc hu hf,√(r/3),by positivity,fun x hx => ?_⟩
  by_cases h : x = 0
  · subst x; exact ⟨_,origin _ _,tendsto_const_nhds⟩
  obtain ⟨X,hX,he,_⟩ := start hk hc hu hf h
  subst x
  apply (basin_iff hf hX).mpr
  apply hd X hX
  have hle : X.s 0 ≤ 3*‖pack X 0‖^2 := (norm_bounds (pack X 0)).2
  have hh := (Real.lt_sqrt (norm_nonneg _)).mp hx
  linarith

theorem global_iff (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) :
    ODE.GAS (field C F) ↔ ∀ X : Path, Physical C F X → Tendsto X.s atTop (𝓝 0) := by
  refine ⟨fun h X hX => (basin_iff hf hX).mp (h.2 _),fun hd => ⟨stable hk hc hu hf,?_⟩⟩
  intro x
  by_cases h : x = 0
  · subst x; exact ⟨_,origin _ _,tendsto_const_nhds⟩
  obtain ⟨X,hX,he,_⟩ := start hk hc hu hf h
  subst x
  exact (basin_iff hf hX).mpr (hd _ hX)

end Space
end Stability.Slit
