import Stability.Section07.HomDecayAngular
import Stability.Section05.Calculus

/-! # Strict loss in each direction in Theorem 7.3(ii)

Once all remaining hits point down, the next integer level above the
current phase bounds every later phase. The bound may vary with the
direction. Positive damping then forces the logarithmic gain to tend
to minus infinity. -/

namespace Stability.Homogeneous
open Set Filter

variable {θ g b B : ℝ → ℝ} {δ w : ℝ}

/-- Only hits at sufficiently late times need to be downward. -/
theorem phase_ceiling (hw : 0 < w)
    (hd : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hp : ∀ᶠ t in atTop, (∃ j : ℤ, θ t = (j:ℝ)*w) → g t < 0) :
    ∃ M : ℝ, ∀ t ∈ Ici 0, θ t ≤ M := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hp.and (eventually_ge_atTop (0:ℝ)))
  have h₀ := (hT T le_rfl).2
  have hc : ContinuousOn θ (Ici 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image
    (hc.mono Icc_subset_Ici_self)
  obtain ⟨j,hj⟩ := exists_int_gt (θ T / w)
  have hlevel := (div_lt_iff₀ hw).mp hj
  refine ⟨max C ((j:ℝ)*w),fun t ht => ?_⟩
  rcases le_total t T with h|h
  · exact (hC (mem_image_of_mem θ ⟨ht,h⟩)).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  exact image_le_of_deriv_right_lt_deriv_boundary (a := T) (b := t)
    (f := θ) (f' := g) (B := fun _ => (j:ℝ)*w) (B' := fun _ => 0)
    (hc.mono (fun _ hs => h₀.trans hs.1))
    (fun s hs => (hd s (h₀.trans hs.1)).hasDerivWithinAt) hlevel.le
    (fun _ => hasDerivAt_const _ _) (fun s hs he => (hT s hs.1).1 ⟨j,he⟩)
    (right_mem_Icc.mpr h)

/-- A stationary direction has radial rate −δ. On a moving direction
the radial rate equals the phase velocity less δ, and eventually every
remaining hit is downward. -/
def DampedPhase (b : ℝ → ℝ) (δ w : ℝ) : Prop :=
  (∀ t ∈ Ici 0, b t = -δ) ∨
    ∃ θ g : ℝ → ℝ, (∀ t ∈ Ici 0, HasDerivAt θ (g t) t) ∧
      (∀ t ∈ Ici 0, b t = g t - δ) ∧
      ∀ᶠ t in atTop, (∃ j : ℤ, θ t = (j:ℝ)*w) → g t < 0

namespace DampedPhase

theorem stationary (h : ∀ t ∈ Ici 0, b t = -δ) : DampedPhase b δ w := Or.inl h

theorem downward (hd : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, b t = g t - δ)
    (hp : ∀ t ∈ Ici 0, (∃ j : ℤ, θ t = (j:ℝ)*w) → g t < 0) :
    DampedPhase b δ w :=
  Or.inr ⟨θ,g,hd,hb,(eventually_ge_atTop (0:ℝ)).mono fun t ht => hp t ht⟩

/-- Finiteness of upward hits suffices in the presence of transversality.
The number of downward hits is unrestricted. -/
theorem finite_upward (hd : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, b t = g t - δ)
    (ht : ∀ t ∈ Ici 0, (∃ j : ℤ, θ t = (j:ℝ)*w) → g t ≠ 0)
    (hf : {t | 0 ≤ t ∧ 0 < g t ∧ ∃ j : ℤ, θ t = (j:ℝ)*w}.Finite) :
    DampedPhase b δ w := by
  obtain ⟨T,hT⟩ := hf.bddAbove
  refine Or.inr ⟨θ,g,hd,hb,?_⟩
  filter_upwards [eventually_gt_atTop T,eventually_ge_atTop (0:ℝ)] with t h h₀
  intro he
  exact lt_of_le_of_ne (le_of_not_gt fun hp => h.not_ge (hT ⟨h₀,hp,he⟩)) (ht t h₀ he)

/-- On the positively oriented part of the chart the symbolic argument
gives finiteness of the whole forward hit set. -/
theorem finite_hits (hd : ∀ t ∈ Ici 0, HasDerivAt θ (g t) t)
    (hb : ∀ t ∈ Ici 0, b t = g t - δ)
    (hf : {t | 0 ≤ t ∧ ∃ j : ℤ, θ t = (j:ℝ)*w}.Finite) :
    DampedPhase b δ w := by
  obtain ⟨T,hT⟩ := hf.bddAbove
  refine Or.inr ⟨θ,g,hd,hb,?_⟩
  filter_upwards [eventually_gt_atTop T,eventually_ge_atTop (0:ℝ)] with t h h₀
  exact fun he => (h.not_ge (hT ⟨h₀,he⟩)).elim

theorem decay (h : DampedPhase b δ w) (hw : 0 < w) (hδ : 0 < δ)
    (hd : ∀ t ∈ Ici 0, HasDerivAt B (b t) t) : ∃ C, Decay B C δ := by
  have phase : ∃ θ g : ℝ → ℝ, (∀ t ∈ Ici 0, HasDerivAt θ (g t) t) ∧
      (∀ t ∈ Ici 0, b t = g t - δ) ∧ ∃ M : ℝ, ∀ t ∈ Ici 0, θ t ≤ M := by
    rcases h with hs | ⟨θ,g,hθ,hb,hp⟩
    · exact ⟨fun _ => 0,fun _ => 0,fun t _ => hasDerivAt_const _ _,
        fun t ht => by simpa using hs t ht,0,fun _ _ => le_rfl⟩
    exact ⟨θ,g,hθ,hb,phase_ceiling hw hθ hp⟩
  obtain ⟨θ,g,hθ,hb,M,hM⟩ := phase
  refine ⟨B 0 + M - θ 0,fun t ht => (hd t ht).continuousAt.continuousWithinAt,hδ,?_⟩
  intro t ht
  have he := Angle.endpoints (f := fun s => B s - (θ s - δ*s)) ht (by
    intro s hs
    have h' := (hd s hs.1).fun_sub
      ((hθ s hs.1).fun_sub ((hasDerivAt_id' s).const_mul δ))
    simpa only [mul_one,hb s hs.1,sub_self] using h')
  linarith [hM t ht]

theorem tendsto (h : DampedPhase b δ w) (hw : 0 < w) (hδ : 0 < δ)
    (hd : ∀ t ∈ Ici 0, HasDerivAt B (b t) t) : Tendsto B atTop atBot := by
  obtain ⟨_,hc⟩ := h.decay hw hδ hd
  exact hc.tendsto

theorem loss (h : DampedPhase b δ w) (hw : 0 < w) (hδ : 0 < δ)
    (hd : ∀ t ∈ Ici 0, HasDerivAt B (b t) t) : ∃ t : ℝ, 0 < t ∧ B t < 0 :=
  ((eventually_gt_atTop (0:ℝ)).and ((h.tendsto hw hδ hd).eventually
    (eventually_lt_atBot 0))).exists

end DampedPhase

open Plane

/-- The per-direction cutoff in the hit argument need not be uniform.
The compactness argument supplies uniform decay after strict loss is known. -/
theorem gas_of_damped_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → E} {k : ℕ} {φ : E → ℝ → E} {B b : E → ℝ → ℝ}
    (hf : LocallyLipschitz F) (hz : F 0 = 0)
    (hom : ∀ r : ℝ, 0 < r → ∀ y, F (r • y) = r^(k+1) • F y)
    (hc : ContinuousOn (fun z : E × ℝ => B z.1 z.2) (Metric.sphere 0 1 ×ˢ Ici 0))
    (ha : ∀ u, ‖u‖ = 1 → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → B u (s+t) = B u s + B (φ u s) t)
    (h₀ : ∀ u, ‖u‖ = 1 → φ u 0 = u ∧ B u 0 = 0)
    (hang : ∀ u, ‖u‖ = 1 → ∀ t : ℝ, 0 ≤ t →
      ‖φ u t‖ = 1 ∧ HasDerivAt (B u) (b u t) t ∧
        HasDerivAt (φ u) (F (φ u t) - b u t • φ u t) t)
    (hw : 0 < w) (hδ : 0 < δ) (hp : ∀ u, ‖u‖ = 1 → DampedPhase (b u) δ w) :
    ODE.GAS F :=
  gas_of_directional_loss hf hz hom hc ha h₀ hang
    (fun u hu => (hp u hu).loss hw hδ (fun t ht => (hang u hu t ht).2.1))

end Stability.Homogeneous
