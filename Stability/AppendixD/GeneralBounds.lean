import Stability.AppendixD.GeneralSections

/-! # Uniform bounds for the general field in Appendix D

A strip [η,2η] on which the turn estimate forbids upward passage
suffices for large values of the fixed trajectory parameter. A
pointwise derivative sign suffices on its complement. The two
strips need not be the same.
-/
noncomputable section
namespace Stability.Isolation.Passage
open Plane Real Set Filter Topology Stability.Isolation.Geometry

structure RadialData (f : Evolution State) (T : State → ℝ) (G : ℝ → ℝ) : Prop where
  compact : ∀ H : ℝ, ∃ m M : ℝ, 0 < m ∧ ∀ u, T u ≤ H → ∀ t, 0 < t → f.live u t →
    X (f.run u t) ≤ m ∨ M ≤ X (f.run u t) →
      ∃ d : ℝ, HasDerivAt (X ∘ f.run u) d t ∧ d ≤ 0
  turns : ∀ η : ℝ, 0 < η → ∀ᶠ w in atTop, ∀ u, T u = w → ∀ a b, 0 ≤ a → a ≤ b →
    f.live u b → MapsTo (X ∘ f.run u) (Icc a b) (Icc η (2*η)) →
      Sections (G w) η a b (X ∘ f.run u)

variable {f : Evolution State} {T : State → ℝ} {G : ℝ → ℝ} {u : State} {η t : ℝ}

theorem barrier (ht : 0 ≤ t) (hl : f.live u t) (hη : 0 < η) (hx : X u < η)
    (hd : ∀ r, 0 < r → f.live u r → X (f.run u r) ∈ Icc η (2*η) →
      ∃ d : ℝ, HasDerivAt (X ∘ f.run u) d r ∧ d ≤ 0) :
    X (f.run u t) < 2*η := by
  by_contra! he
  have hc := continuous_X.comp_continuousOn (Evolution.continuous_run hl)
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,hr⟩ := Pulses.last_passage ht hη hc
    (by simpa [f.start] using hx) he
  have hlt : a < b := hab.lt_of_ne (by intro hh; rw [hh] at h₁; linarith)
  have hv (r) (h : r ∈ Ioo a b) := hd r (ha.trans_lt h.1)
    (Evolution.live_mono hl ⟨ha.trans h.1.le,h.2.le.trans hb⟩) (hr (Ioo_subset_Icc_self h))
  obtain ⟨r,h,hs⟩ := exists_deriv_eq_slope _ hlt (hc.mono (Icc_subset_Icc ha hb))
    (fun r h => (hv r h).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd',hle⟩ := hv r h
  rw [hd'.deriv,h₁,h₂] at hs
  exact (not_lt_of_ge hle) (hs.symm ▸ div_pos (by linarith) (sub_pos.mpr hlt))

theorem RadialData.turn_bound (r : RadialData f T G) (hη : 0 < η)
    (hg : ∀ᶠ w in atTop, G w ≤ η/2) :
    ∃ H, ∀ u, H ≤ T u → X u < η → ∀ t, 0 ≤ t → f.live u t → X (f.run u t) < 2*η := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hg.and (r.turns η hη))
  refine ⟨H,fun u hu hx t ht hl => ?_⟩
  by_contra! he
  have hc := continuous_X.comp_continuousOn (Evolution.continuous_run hl)
  obtain ⟨a,b,ha,hab,hb,h₁,h₂,hr⟩ := Pulses.last_passage ht hη hc
    (by simpa [f.start] using hx) he
  obtain ⟨hg',hs⟩ := hH _ hu
  exact (hs u rfl a b ha hab (Evolution.live_mono hl ⟨ha.trans hab,hb⟩) hr).exclude
    hg' hη hab h₁ h₂ hr

theorem RadialData.stable (r : RadialData f T G)
    (hg : ∀ η : ℝ, 0 < η → ∀ᶠ w in atTop, G w ≤ η) : f.LS := by
  intro ε hε
  let a := ε^2/4
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨H,hH⟩ := r.turn_bound ha (hg _ (by positivity))
  obtain ⟨m,M,hm,hD⟩ := r.compact H
  let b := min a (m/2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨√b/2,by positivity,fun u hu => ?_⟩
  have hx : X u < b := by
    nlinarith [Real.sq_sqrt hb.le,X_le u,norm_nonneg u]
  have hbound (t) (ht : 0 ≤ t) (hl : f.live u t) : ‖f.run u t‖ < ε := by
    have h : X (f.run u t) < 2*a := by
      rcases le_total H (T u) with he|he
      · exact hH u he (hx.trans_le (min_le_left _ _)) t ht hl
      have hb' : b ≤ m/2 := min_le_right _ _
      exact (barrier ht hl hb hx (fun r hr h₁ h₂ =>
        hD u he r hr h₁ (Or.inl (by linarith [h₂.2])))).trans_le
          (by linarith [show b ≤ a from min_le_left _ _])
    unfold a at h
    nlinarith [norm_sq (f.run u t)]
  intro t ht
  have hl := f.continuation u ε (fun t ht hl => (hbound t ht hl).le) t ht
  exact ⟨hl,hbound t ht hl⟩

end Stability.Isolation.Passage
