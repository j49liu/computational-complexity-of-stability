import Stability.Section07.Trace

/-! The physical model follows from the geometric and symbolic data on
the unit ball. All time shifts, including entry from the exterior,
refer to solutions of the original field. -/
noncomputable section
namespace Stability.Radial
open Plane Pad Power Euler Filter Topology Real Set PortWalk Rates.Universal

attribute [local instance] Machine.top Machine.compact Machine.hausdorff
variable {n e : ℕ} {K : ℝ} {F : Space n → Space n} {x : Space n}
  {A : Law F} {B : Frame e K} {b : Budget} {u : ℝ → Space n}

/-- Chart obligations. The first concerns arbitrary starts and records
only the observed data at the two inspections. The second concerns
the selected lifts of the bi-infinite computations. -/
structure Network (A : Law F) (B : Frame e K) (b : Budget) : Prop where
  perturbation : Continuous A.χ
  exponent : b.threshold B.R B.w A.γ A.d A.J (by linarith [B.large])
    B.turn A.damping ≤ A.k
  readings : ∀ x u, ODE.Solves F x u → x ≠ 0 → radius x ≤ 1 →
    ∃ z ∈ Icc 0 B.w, B.Itinerary u (A.phase u z)
  selected : ∀ i, ¬ U e i → ∃ x z, radius x ^ 2 = B.S.q i ∧
    ∀ u, ODE.Solves F x u → ∃ σ, Chart A B b i u (A.phase u z) σ

namespace Network
variable (h : Network A B b) (hf : LocallyLipschitz F)
include h hf

theorem turns (hu : ODE.Solves F x u) (hx : x ≠ 0) (hm : radius x ≤ 1) :
    ∃ φ, A.Angle x u φ ∧ 0 ≤ φ 0 ∧ B.Crossings u φ := by
  obtain ⟨z,hz,hi⟩ := h.readings x u hu hx hm
  have ha := A.angle hf h.perturbation hu hx hm z
  exact ⟨_,ha,by simpa using hz.1,hi.crossings ha.cont (by simpa using hz.2)⟩

theorem initial_segment (hu : ODE.Solves F x u) {t : ℝ} (ht : 0 ≤ t) :
    Segment B.S B.H (radius x ^ 2) (radius (u t)^2) := by
  by_cases hz : x = 0
  · subst x
    have he : ODE.Solves F 0 (fun _ => 0) := by
      refine ⟨rfl,fun _ _ => ?_⟩
      simp only [A.zero]
      exact hasDerivWithinAt_const _ _ _
    left
    rw [hu.unique he hf (show t ∈ Ici 0 from ht),radius_zero]
    simp
  by_cases hm : radius x ≤ 1
  · obtain ⟨φ,ha,h₀,hc⟩ := h.turns hf hu hz hm
    simpa only [hu.1] using Frame.segment ha h₀ hc ht
  have hp := (lt_of_not_ge hm).le
  have cap (s : ℝ) (hs : 0 ≤ s) := A.cap hu hp le_rfl hs
  exact .inl ((pow_le_pow_left₀ (sqrt_nonneg _) (cap t ht) 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) B.H_one))

theorem segments (hu : ODE.Solves F x u) {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t) :
    Segment B.S B.H (radius (u a)^2) (radius (u t)^2) := by
  simpa using h.initial_segment hf (translate hu ha) (sub_nonneg.mpr ht)

theorem inspect (M : ∀ i, Machine e i) (hu : ODE.Solves F x u)
    (hc : ∃ c, 0 < c ∧ ∀ t, 0 ≤ t → c ≤ radius (u t)) :
    Inspections B.S M (fun t => radius (u t)^2) := by
  obtain ⟨c,hc,hb⟩ := hc
  obtain ⟨a,ha,he⟩ := A.entry hu
  have hx : u a ≠ 0 := by
    intro hh
    have hh' := hb a ha
    rw [hh,radius_zero] at hh'
    exact hc.not_ge hh'
  obtain ⟨φ,hh,_,ht⟩ := h.turns hf (translate hu ha) hx he
  exact inspections_translate ha (Frame.inspect hh ht M hc
    (fun t ht => hb _ (add_nonneg ha ht)))

theorem lift (i : ℕ) (hi : ¬ U e i) :
    ∃ x u, ODE.Solves F x u ∧ radius x ^ 2 = B.S.q i ∧ Protected (B.S.q i) (radius ∘ u) := by
  obtain ⟨x,z,hx,hy⟩ := h.selected i hi
  obtain ⟨u,hu⟩ := forward hf A.inward x
  obtain ⟨σ,hσ⟩ := hy _ hu
  have hn : x ≠ 0 := by
    intro he
    rw [he,radius_zero,zero_pow (by norm_num)] at hx
    exact (B.S.pos i).ne hx
  have hm : radius x ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [hx,one_pow]
    change 1/B.R^(e + B.T i + 1) ≤ 1
    exact div_le_self zero_le_one (one_le_pow₀ (by linarith [B.large]))
  exact ⟨_,_,hu,hx,hσ.protected_orbit (A.angle hf h.perturbation hu hn hm z) hx h.exponent⟩

theorem model (M : ∀ i, Machine e i) : Model F radius K B.S M := by
  refine ⟨hf,forward hf A.inward,radius_zero,radius_cont.continuousAt,norm_le_radius,
    B.K_pos,⟨B.H,B.H_pos.le,B.H_le,B.cost,fun _ _ hu _ _ ha ht => h.segments hf hu ha ht⟩,
    fun _ _ => h.inspect hf M,fun i hi => h.lift hf i ?_⟩
  exact (M i).detects.mp (((M i).ports.twoSided_iff_walk (M i).closed).mpr hi)

end Network
end Stability.Radial
