import Stability.Section07.HomOrbit
import Stability.Section07.HomDecayClock

/-! # Decay with an equivalent norm on the angular section

The direction vectors need only have norm between K and 1. The upper
bound controls the radius along the reconstructed orbit. The lower bound
at the initial point converts this estimate into the amplification
factor exp C / K in the ambient norm. -/

noncomputable section
namespace Stability.Homogeneous
open Plane Real Filter Topology Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {k : ℕ} {x : E} {y : ℝ → E} {B : ℝ → ℝ} {K C c : ℝ}

theorem Orbit.solve_decay (p : Orbit F K x y B) (hK : 0 < K)
    (hom : Homogeneous (k+1) F) (hc : 0 < c)
    (hb : ∀ t : ℝ, 0 ≤ t → B t - B 0 ≤ C - c*t) :
    ∃ z : ℝ → E, ODE.Solves F x z ∧ Tendsto z atTop (𝓝 0) ∧
      ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ exp C / K * ‖x‖ := by
  have h : Decay B (C+B 0) c :=
    ⟨fun t _ => (p.tangent t).choose_spec.1.continuousAt.continuousWithinAt,
      hc,fun t ht => by linarith [hb t ht]⟩
  let clock := h.clock zero_lt_one (Nat.cast_nonneg k)
  let τ := clock.orderIso.symm
  let Y := fun t => exp (B t) • y t
  have upper (t : ℝ) : ‖Y t‖ ≤ exp (B t) := by
    rw [show Y t = exp (B t) • y t from rfl,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (p.upper t)
  refine ⟨Y ∘ τ,⟨by simp [Y,τ,p.start],?_⟩,?_,?_⟩
  · intro t ht
    have ht' : 0 ≤ τ t := clock.symm_nonneg ht
    have hd : HasDerivAt τ ((1*exp (-(k:ℝ) * B (max (τ t) 0)))⁻¹) t :=
      clock.symm_hasDerivAt t
    rw [max_eq_left ht',one_mul,neg_mul,exp_neg,exp_nat_mul,inv_inv] at hd
    have he := (p.transport hom (τ t)).scomp t hd
    rw [smul_inv_smul₀ (pow_ne_zero _ (exp_pos _).ne')] at he
    exact he.hasDerivWithinAt
  · have hy : Tendsto Y atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) upper h.radius)
    exact hy.comp clock.symm_tendsto_atTop
  intro t ht
  calc
    ‖(Y ∘ τ) t‖ ≤ exp (B (τ t)) := upper _
    _ ≤ exp (C+B 0) := h.amplification (clock.symm_nonneg ht)
    _ = exp C / K * (exp (B 0) * K) := by rw [exp_add]; field_simp
    _ ≤ exp C / K * ‖x‖ := by
      rw [← p.start,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (p.lower 0)
        (exp_pos _).le) (by positivity)

theorem gas_of_orbit_decay (hK : 0 < K) (hom : Homogeneous (k+1) F) (hf : LocallyLipschitz F)
    (hd : ∃ C c : ℝ, 0 < c ∧ ∀ x : E, x ≠ 0 →
      ∃ y B, Orbit F K x y B ∧ ∀ t : ℝ, 0 ≤ t → B t - B 0 ≤ C - c*t) :
    ODE.GAS F := by
  obtain ⟨C,c,hc,h⟩ := hd
  have sol (x : E) :
      ∃ z : ℝ → E, ODE.Solves F x z ∧ Tendsto z atTop (𝓝 0) ∧
        ∀ t : ℝ, 0 ≤ t → ‖z t‖ ≤ exp C / K * ‖x‖ := by
    by_cases hx : x = 0
    · subst x
      have hz : F 0 = 0 := by simpa using hom 0 0
      refine ⟨fun _ => 0,⟨rfl,fun t _ => ?_⟩,tendsto_const_nhds,by simp⟩
      simpa only [hz] using (hasDerivAt_const t (0:E)).hasDerivWithinAt (s := Ici 0)
    obtain ⟨y,B,p,hb⟩ := h x hx
    exact p.solve_decay hK hom hc hb
  constructor
  · intro ε hε
    have hpos := div_pos (exp_pos C) hK
    refine ⟨ε / (exp C / K),div_pos hε hpos,fun x hx => ?_⟩
    obtain ⟨z,hz,_,hb⟩ := sol x
    refine ⟨⟨z,hz⟩,fun γ hγ t ht => ?_⟩
    rw [hγ.unique hz hf (mem_Ici.mpr ht)]
    exact (hb t ht).trans_lt ((lt_div_iff₀' hpos).mp hx)
  intro x
  obtain ⟨z,hz,ht,_⟩ := sol x
  exact ⟨z,hz,ht⟩

end Stability.Homogeneous
