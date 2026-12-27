import Stability.Section03.LSCrossings

/-! # Passage through a radial strip

Measure the clock in turns for the partition, then convert back to
radians for the complete-turn expansion. This also gives the turn
control used to bound large forward excursions. -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d e : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Axis m → ℕ}
  {A : Coded P a D J d} {T : ℝ}
  {p : ℝ → Point} {S : Set ℝ} {θ φ : ℝ → ℝ}

theorem scale (A : Coded P a D J d) : 1 ≤ c^A.M :=
  one_le_pow₀ (by unfold c; linarith [pi_gt_three])

theorem Crossings.step (h : A.Crossings e T) : (T^A.B)⁻¹ ∈ Ioc (0:ℝ) 1 :=
  ⟨inv_pos.mpr (pow_pos h.pos _),inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [h.large]))⟩

theorem drift_small (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, drift n T ≤ ε := by
  have hl : Tendsto (fun T : ℝ => drift n T) atTop (𝓝 0) := by
    simpa only [drift,zero_mul] using (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0)) :
      Tendsto (fun T : ℝ => 1 / T^2) atTop (𝓝 0)).mul_const ((1+(n:ℝ))*c)
  exact hl.eventually (ge_mem_nhds hε)

theorem control (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    {s u δ : ℝ} (hi : Icc s u ⊆ S)
    (hx : ∀ v ∈ Icc s u, wSq (p v) + 2 ≤ T) (hd : drift A.n T ≤ δ) :
    TurnControl (test P a D e T) (fun v => wSq (p v)) (fun v => θ v / c)
      s u (c^A.M) (T^A.B)⁻¹ δ := by
  have hc := c_pos
  refine ⟨fun v hv => ((hl.clock _ (hi hv)).continuousAt.div_const c).continuousWithinAt,
    fun _ ha _ hb hab => div_le_div_of_nonneg_right
      (hl.mono.monotoneOn (hi ha) (hi hb) hab) hc.le,?_,?_⟩
  · intro a ha b hb hab hθ
    have he : θ b ≤ θ a + c := by
      apply (div_le_div_iff_of_pos_right hc).mp
      rwa [add_div,div_self hc.ne']
    exact (le_abs_self _).trans ((short h hl (hi ha) (hi hb) hab he (by linarith [hx a ha])).trans hd)
  intro a ha b hb hab j hj hθ
  have he : θ b = θ a + c := by
    apply (div_left_inj' hc.ne').mp
    rwa [add_div,div_self hc.ne']
  exact ⟨φ a,(whole h hl (hi ha) (hi hb) hab j ((div_eq_iff hc.ne').mp hj) he (hx a ha)).1⟩


theorem along (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    {s u η : ℝ} (hi : Icc s u ⊆ S) (hsu : s ≤ u) (hη : η ∈ Ioo (0:ℝ) (1/4))
    (hr : MapsTo (fun v => wSq (p v)) (Icc s u) (Icc η (2*η)))
    (hd : drift A.n T ≤ η/4) :
    Along (test P a D e T) (c^A.M) (T^A.B)⁻¹ η (wSq (p s)) (wSq (p u)) := by
  have h₁ (v) (hv : v ∈ Icc s u) : wSq (p v) ≤ 1 := by
    have hu : wSq (p v) ≤ 2*η := (hr hv).2
    linarith [hη.2]
  exact (control h hl hi (fun v hv => by linarith [h₁ v hv,h.large]) hd).along
    hsu hη.1.le (fun _ hv => ⟨(hr hv).1,h₁ _ hv⟩)

/-- A constant passage uses no full turns. Its witness can use any
sufficiently large clock parameter. -/
theorem idle_passage (G : ℝ → ℝ → ℝ → ℝ) (B x : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ T C μ : ℝ, B ≤ T ∧ 1 ≤ C ∧ 0 < μ ∧ Along (G T) C μ η x x :=
  ⟨B,1,1,le_rfl,le_rfl,zero_lt_one,fun _ => x,0,0,
    by simp; positivity,by simp; positivity,by simp⟩

theorem high_control (h : A.Crossings e T)
    (hl : Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,h.pos⟩ p S θ φ)
    {s u R : ℝ} (hi : Icc s u ⊆ S)
    (hr : MapsTo (fun v => wSq (p v)) (Icc s u) (Icc R (R+1)))
    (hT : R + 3 ≤ T) (hd : drift A.n T ≤ 1/4) :
    ∃ θ C μ, 1 ≤ C ∧ 0 < μ ∧ TurnControl (test P a D e T) (fun v => wSq (p v))
      θ s u C μ (1/4) := by
  refine ⟨_,_,_,A.scale,h.step.1,control h hl hi ?_ hd⟩
  intro v hv
  have hv' : wSq (p v) ≤ R+1 := (hr hv).2
  linarith

end Stability.Pulses.Word.Coded
