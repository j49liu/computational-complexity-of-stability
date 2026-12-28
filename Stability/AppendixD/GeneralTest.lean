import Stability.AppendixD.GeneralBounds

/-! # Passing from the two radial estimates to the LS reduction

The data below concern finite live arcs and one-turn advances only.
Continuation, the bounded-set quantifiers and both directions of the
index-set equivalence follow from these local estimates.
-/
noncomputable section
namespace Stability.Isolation.Passage
open Plane Real Set Filter Topology Stability.Isolation.Geometry

variable {f : Evolution State} {T : State → ℝ} {G : ℝ → ℝ} {F : State → State}

theorem RadialData.uniform (r : RadialData f T G)
    (hg : ∀ w, 0 < w → G w ≤ 1/4) (R : ℝ) :
    ∃ L, ∀ u, ‖u‖ ≤ R → ∀ t, 0 ≤ t → f.live u t ∧ ‖f.run u t‖ ≤ L := by
  let η := 4*R^2+1
  have hη : 0 < η := by unfold η; positivity
  have he : ∀ᶠ w in atTop, G w ≤ η/2 := by
    filter_upwards [eventually_gt_atTop 0] with w hw
    unfold η
    nlinarith [hg w hw,sq_nonneg R]
  obtain ⟨H,hH⟩ := r.turn_bound hη he
  obtain ⟨_,M,_,hD⟩ := r.compact H
  let b := max η M
  have hb : η ≤ b := le_max_left _ _
  have hm : M ≤ b := le_max_right _ _
  refine ⟨√(2*b),fun u hu => ?_⟩
  have hx : X u < η := by
    unfold η
    linarith [X_le u,pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have bound (t) (ht : 0 ≤ t) (hl : f.live u t) : ‖f.run u t‖ ≤ √(2*b) := by
    apply le_sqrt_of_sq_le
    apply (norm_sq _).trans
    rcases le_total H (T u) with he|he
    · linarith [hH u he hx t ht hl]
    exact (barrier ht hl (hη.trans_le hb) (hx.trans_le hb)
      (fun r hr h₁ h₂ => hD u he r hr h₁ (Or.inr (hm.trans h₂.1)))).le
  intro t ht
  have hl := f.continuation u _ bound t ht
  exact ⟨hl,bound t ht hl⟩

theorem RadialData.images (r : RadialData f T G)
    (hg : ∀ w, 0 < w → G w ≤ 1/4) (hr : ODE.Realizes f F) :
    Gaussian.BoundedImages F := by
  apply (PowerPadding.orbit_bound_iff _).mp
  constructor
  · intro x
    obtain ⟨L,h⟩ := r.uniform hg ‖x‖
    exact ⟨_,hr.solve x (fun t ht => (h x le_rfl t ht).1)⟩
  intro S hS
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hS
  obtain ⟨L,hL⟩ := r.uniform hg R
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨L,?_⟩
  rintro _ ⟨u,hu,γ,hγ,t,ht,rfl⟩
  rw [← (hr.maximal u γ hγ t ht).2]
  exact (hL u (hR u hu) t ht).2

/-- Starting on the section with squared radius √s, the first turn
may already reach the target. In that case no advance is required. -/
def Starts (f : Evolution State) (G : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ η ∈ Ioo (0:ℝ) 1, ∀ᶠ w in atTop,
    ∃ u, X u = √(w⁻¹) ∧
      ((∀ t, 0 ≤ t → f.live u t ∧ X (f.run u t) < η) →
        Launch (X ∘ f.run u) (G w) w⁻¹ η C)

theorem Starts.unstable (r : Starts f G) {γ : ℝ} (hp : 0 < γ)
    (hg : ∃ᶠ w in atTop, 2*γ ≤ G w) : ¬ f.LS := by
  rintro h
  obtain ⟨C,hC,h₀⟩ := r
  have hc : 0 < C := by linarith
  let η := min (1/2) (γ/4 / C)
  have hη : η ∈ Ioo (0:ℝ) 1 := ⟨by unfold η; positivity,
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have hk := (le_div_iff₀' hc).mp (show η ≤ γ/4 / C from min_le_right _ _)
  have hη' := hη.1
  obtain ⟨δ,hδ,hs⟩ := h (√η/2) (by positivity)
  have hl : Tendsto (fun w : ℝ => √(w⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).sqrt
  have h₁ : ∀ᶠ w : ℝ in atTop, √(w⁻¹) < δ^2 := hl.eventually (gt_mem_nhds (by positivity))
  have h₂ : ∀ᶠ w : ℝ in atTop, √(w⁻¹) < γ/4/(C+1) :=
    hl.eventually (gt_mem_nhds (by positivity))
  obtain ⟨w,hw,hpos,hδ',hγ,u,hx,ht⟩ :=
    (hg.and_eventually ((eventually_gt_atTop 0).and (h₁.and (h₂.and (h₀ η hη))))).exists
  have hu : ‖u‖ < δ := by nlinarith [norm_sq u]
  have he (t : ℝ) (ht : 0 ≤ t) : f.live u t ∧ X (f.run u t) < η := by
    obtain ⟨ha,hb⟩ := hs u hu t ht
    exact ⟨ha,by nlinarith [sq_sqrt hη'.le,norm_nonneg (f.run u t),X_le (f.run u t)]⟩
  obtain ⟨v,hv,hv'⟩ := (ht he).hit hw hp hk
    ((lt_div_iff₀' (by positivity : 0 < C+1)).mp hγ).le (inv_pos.mpr hpos)
  exact (he v hv).2.not_ge hv'

theorem general {B G : ℕ → ℝ → ℝ} (h : Arithmetic.Tests B G) (e : ℕ)
    (hr : ODE.Realizes f F) (r : RadialData f T (G e)) (hs : Starts f (G e)) :
    Gaussian.BoundedImages F ∧ (ODE.LS F ↔ FiniteRows e) := by
  refine ⟨r.images (h.upper e) hr,hr.ls.symm.trans ⟨?_,fun he => r.stable (h.rows e he)⟩⟩
  intro hl j
  by_contra hj
  exact hs.unstable (by unfold Arithmetic.gamma; positivity) (h.row e j hj) hl

end Stability.Isolation.Passage
