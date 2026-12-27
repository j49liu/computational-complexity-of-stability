import Stability.Section08.Clock

/-! # A scalar clock that compensates a radial loss

The new coordinate can start negative. As long as it is nonpositive,
the sum of its square and the spatial energy is nonincreasing. Once
it becomes nonnegative the first component runs forward. -/
noncomputable section
namespace Stability.Uniform.Balance
open Plane Set Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → E} {V : E → ℝ} {x : ℝ → E} {z : ℝ → ℝ} {a b : ℝ}

def field (f : E → E) (V : E → ℝ) (p : E × ℝ) : E × ℝ := (p.2 • f p.1,V p.1)

def Controlled (f : E → E) (V : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p : E, ‖p‖ < δ →
    ∃ γ, ODE.Solves f p γ ∧ ∀ T : ℝ, 0 ≤ T →
      ‖γ T‖ < ε ∧ 2 * (∫ s in (0:ℝ)..T, V (γ s)) < ε^2

structure Energy (f : E → E) (V : E → ℝ) where
  Q : E → ℝ
  smooth : Differentiable ℝ Q
  zero : Q 0 = 0
  lower : ∀ p, ‖p‖^2 ≤ Q p
  loss : ∀ p, 0 ≤ fderiv ℝ Q p (f p) + 2 * V p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem monotone_clock (hV : ∀ p, 0 ≤ V p)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (V (x t)) t) :
    MonotoneOn z (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht => (hz t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hz t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hz t (interior_subset ht)).deriv]; exact hV _)

theorem Energy.backward (H : Energy f V) (hab : a ≤ b)
    (hx : ∀ t ∈ Icc a b, HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (V (x t)) t)
    (hn : ∀ t ∈ Icc a b, z t ≤ 0) :
    H.Q (x b) + z b ^ 2 ≤ H.Q (x a) + z a ^ 2 := by
  let W (s : ℝ) := H.Q (x s) + z s ^ 2
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt W (z t * (fderiv ℝ H.Q (x t) (f (x t)) + 2 * V (x t))) t := by
    convert ((H.smooth (x t)).hasFDerivAt.comp_hasDerivAt t (hx t ht)).add
      ((hz t ht).pow 2) using 1
    · rfl
    · rw [map_smul,smul_eq_mul]
      ring
  have ha : AntitoneOn W (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    rw [(hd t (interior_subset ht)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (hn t (interior_subset ht)) (H.loss _)
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab


/-- The split may occur at either endpoint. If the initial clock is
positive, the forward part starts immediately. -/
theorem Energy.split (H : Energy f V) (hV : ∀ p, 0 ≤ V p) (hb : 0 ≤ b)
    (hx : ∀ t ∈ Icc 0 b, HasDerivAt x (z t • f (x t)) t)
    (hz : ∀ t ∈ Icc 0 b, HasDerivAt z (V (x t)) t) :
    ∃ a ∈ Icc 0 b, H.Q (x a) + z a ^ 2 ≤ H.Q (x 0) + z 0 ^ 2 ∧
      (a = b ∨ ∀ t ∈ Icc a b, 0 ≤ z t) := by
  have hm := monotone_clock hV hz
  have h₀ := left_mem_Icc.mpr hb
  have h₁ := right_mem_Icc.mpr hb
  by_cases h : z b ≤ 0
  · exact ⟨b,h₁,H.backward hb hx hz (fun t ht => (hm ht h₁ ht.2).trans h),Or.inl rfl⟩
  by_cases g : 0 ≤ z 0
  · exact ⟨0,h₀,le_rfl,Or.inr fun t ht => g.trans (hm h₀ ht ht.1)⟩
  have hc : ContinuousOn z (Icc 0 b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb hc (show (0:ℝ) ∈ Icc (z 0) (z b)
    from ⟨(not_le.mp g).le,(not_le.mp h).le⟩)
  have hl : Icc 0 a ⊆ Icc 0 b := Icc_subset_Icc_right ha.2
  refine ⟨a,ha,H.backward ha.1 (fun t ht => hx t (hl ht)) (fun t ht => hz t (hl ht))
    (fun t ht => (hm (hl ht) ha ht.2).trans he.le),Or.inr fun t ht => ?_⟩
  exact he.ge.trans (hm ha ⟨ha.1.trans ht.1,ht.2⟩ ht.1)


theorem Energy.small (H : Energy f V) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : E × ℝ, ‖p‖ < δ → H.Q p.1 + p.2 ^ 2 < ε^2 := by
  have hc : Continuous (fun p : E × ℝ => H.Q p.1 + p.2 ^ 2) :=
    (H.smooth.continuous.comp continuous_fst).add (continuous_snd.pow 2)
  have h : ∀ᶠ p : E × ℝ in 𝓝 0, H.Q p.1 + p.2 ^ 2 < ε^2 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa [H.zero] using pow_pos he 2))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,hδ,fun p hp => hd (by rwa [dist_zero_right])⟩

end Stability.Uniform.Balance
