import Stability.AppendixC.SlitFlow

/-! For every solution in the sense of Plane.ODE, the physical field
satisfies the prescribed growth estimate in the Euclidean norm. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate

namespace Space
open Plane
variable {C K : ℝ} {F : ℂ → ℂ} {x : E} {X : Path}


theorem growth (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) {γ : ℝ → E} (hγ : ODE.Solves (field C F) x γ)
    {t : ℝ} (ht : 0 ≤ t) : energy (γ t) ≤ K^2 * energy x := by
  have hl := (field_contDiff C hf).locallyLipschitz
  by_cases hx : x = 0
  · subst x
    rw [hγ.unique (origin C F) hl ht]
    simp [energy,const,Path.s,Path.A,Path.L]
  obtain ⟨X,hX,he,hb⟩ := start hk hc hu hf hx
  subst x
  rw [hγ.unique (solves hX) hl ht]
  exact hb t ht

theorem stable (hk : 1 < K) (hc : 0 < C) (hu : C < K+1/K)
    (hf : Differentiable ℂ F) : ODE.LS (field C F) := by
  intro ε hε
  have hp : 0 < K := by linarith
  refine ⟨ε/(2*K),by positivity,fun x hx => ⟨forward hk hc hu hf x,?_⟩⟩
  intro γ hγ t ht
  have he := (norm_bounds _).1.trans ((growth hk hc hu hf hγ ht).trans
    (mul_le_mul_of_nonneg_left (norm_bounds x).2 (sq_nonneg _)))
  have hδ := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hx
  have hb := pow_lt_pow_left₀ hδ (by positivity) (by decide : (2:ℕ) ≠ 0)
  nlinarith [sq_nonneg (K*‖x‖),norm_nonneg (γ t)]

theorem energy_tendsto {γ : ℝ → E} :
    Tendsto (fun t => energy (γ t)) atTop (𝓝 0) ↔ Tendsto γ atTop (𝓝 0) := by
  constructor
  · intro h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun t => le_sqrt_of_sq_le (norm_bounds (γ t)).1) (by simpa using h.sqrt)
  intro h
  have hh := tendsto_zero_iff_norm_tendsto_zero.mp h
  refine squeeze_zero (fun t => (sq_nonneg _).trans (norm_bounds (γ t)).1)
    (fun t => (norm_bounds (γ t)).2) ?_
  simpa using (hh.pow 2).const_mul (3:ℝ)

theorem basin_iff (hf : Differentiable ℂ F) (hX : Physical C F X) :
    ODE.Basin (field C F) (pack X 0) ↔ Tendsto X.s atTop (𝓝 0) := by
  constructor
  · rintro ⟨γ,hγ,ht⟩
    change Tendsto (fun t => energy (pack X t)) atTop (𝓝 0)
    refine energy_tendsto.mpr (ht.congr' ?_)
    exact (eventually_ge_atTop (0:ℝ)).mono fun _ ht =>
      hγ.unique (solves hX) (field_contDiff C hf).locallyLipschitz ht
  exact fun hs => ⟨_,solves hX,energy_tendsto.mp hs⟩

end Space
end Stability.Slit
