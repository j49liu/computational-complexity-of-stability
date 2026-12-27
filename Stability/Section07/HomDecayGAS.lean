import Stability.Section07.HomDecayClock

/-! # Global asymptotic stability from pointwise angular loss

The angular paths need only be specified for nonzero initial states.
Local uniqueness lets the estimate on a reconstructed solution control
every solution from that state. -/

noncomputable section
namespace Stability.Homogeneous
open Plane Real Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}

/-- The physical radius is bounded by a common multiple of the initial
radius and tends to zero after the change of time. -/
theorem gas_of_angular_decay (hf : LocallyLipschitz F) (hz : F 0 = 0)
    {k C c : ℝ} (hk : 0 ≤ k)
    (hp : ∀ x : E, x ≠ 0 → ∃ B, AngularPath F x B k ∧ Decay B C c) : ODE.GAS F := by
  have sol (x : E) :
      ∃ γ : ℝ → E, ODE.Solves F x γ ∧ Tendsto γ atTop (𝓝 0) ∧
        ∀ t, 0 ≤ t → ‖γ t‖ ≤ ‖x‖ * exp C := by
    by_cases hx : x = 0
    · subst x
      refine ⟨fun _ => 0,⟨rfl,fun t _ => ?_⟩,tendsto_const_nhds,by simp⟩
      simpa only [hz] using (hasDerivAt_const t (0:E)).hasDerivWithinAt (s := Ici 0)
    obtain ⟨B,p,h⟩ := hp x hx
    exact p.solve h hk
  constructor
  · intro ε hε
    refine ⟨ε / exp C,div_pos hε (exp_pos _),fun x hx => ?_⟩
    obtain ⟨γ,hγ,_,hb⟩ := sol x
    refine ⟨⟨γ,hγ⟩,fun δ hδ t ht => ?_⟩
    rw [hδ.unique hγ hf (mem_Ici.mpr ht)]
    exact (hb t ht).trans_lt ((lt_div_iff₀ (exp_pos _)).mp hx)
  intro x
  obtain ⟨γ,hγ,ht,_⟩ := sol x
  exact ⟨γ,hγ,ht⟩

variable {X : Type*} [TopologicalSpace X] {K : Set X} {φ : X → ℝ → X} {B : X → ℝ → ℝ}

/-- Pointwise loss on a compact invariant set of directions suffices
even if the time of the first loss depends on the direction. -/
theorem gas_of_negative_gain (hf : LocallyLipschitz F) (hz : F 0 = 0)
    {k : ℝ} (hk : 0 ≤ k) (hK : IsCompact K)
    (hi : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → φ x t ∈ K)
    (hc : ContinuousOn (fun z : X × ℝ => B z.1 z.2) (K ×ˢ Ici 0))
    (ha : ∀ x ∈ K, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B x (s+t) = B x s + B (φ x s) t)
    (hn : ∀ x ∈ K, ∃ t : ℝ, 0 < t ∧ B x t < 0)
    (hp : ∀ x : E, x ≠ 0 → ∃ u ∈ K, AngularPath F x (B u) k) : ODE.GAS F := by
  obtain ⟨C,c,_,hpos,hb⟩ := uniform_gain_decay_on hK hi hc ha hn
  apply gas_of_angular_decay hf hz hk (C := C) (c := c)
  intro x hx
  obtain ⟨u,hu,hy⟩ := hp x hx
  refine ⟨B u,hy,?_,hpos,hb u hu⟩
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hu,ht⟩)

end Stability.Homogeneous
