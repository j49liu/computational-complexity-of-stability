import Stability.Section08.RadialCurve

/-! # Lyapunov stability and accumulated radial growth

A bound on the angular integral bounds all physical trajectories
linearly in the initial norm. Conversely, stability at a single
tolerance controls every finite angular arc, even when its physical
clock may have finite range. -/

noncomputable section
namespace Stability.Uniform
open Plane Real Angular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {f T : E → E} {R M μ : E → ℝ}

/-- The estimate also supplies forward completeness on the entire space. -/
theorem radial_forward (hf : LocallyLipschitz f) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (hM : Continuous M) (hb : ∀ x, μ x = 1 → 1/4 ≤ M x ∧ M x ≤ 9/4)
    (hF : ∀ x, μ x = 1 → f x = M x • (T x + R x • x))
    {b : ℝ} (hpos : 1 ≤ b) (hunit : ∀ x, μ x = 1 → 1/b ≤ ‖x‖ ∧ ‖x‖ ≤ b)
    (hscale : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ y, μ y = 1 ∧ x = r • y)
    (hex : ∀ x, μ x = 1 → ∃ q, Angular μ T q ∧ q 0 = x)
    (hc : ∀ q, Angular μ T q → Continuous (fun t => R (q t)))
    {L : ℝ} (hl : ∀ q, Angular μ T q → ∀ t, 0 ≤ t → (∫ s in (0:ℝ)..t, R (q s)) ≤ L)
    (x : E) :
    (∃ z, ODE.Solves f x z) ∧
      ∀ z, ODE.Solves f x z → ∀ s, 0 ≤ s → ‖z s‖ ≤ ‖x‖ * (b * exp L * b) := by
  by_cases hx : x = 0
  · subst x
    have h₀ : f 0 = 0 := by simpa [zero_pow (show d ≠ 0 by omega)] using hh 0 0
    have hzero : ODE.Solves f 0 (fun _ => 0) := by
      refine ⟨rfl, fun t _ => ?_⟩
      simpa only [h₀] using (hasDerivAt_const t (0 : E)).hasDerivWithinAt (s := Set.Ici 0)
    refine ⟨⟨_, hzero⟩, fun z hz s hs => ?_⟩
    rw [hz.unique hzero hf hs]
    simp
  have hbp : 0 < b := zero_lt_one.trans_le hpos
  obtain ⟨ρ, hρ, y, hy, rfl⟩ := hscale x hx
  obtain ⟨q, hq, hq₀⟩ := hex y hy
  obtain ⟨hc', hp, hd'⟩ := hq.timing hh hd hM hb hF (hc q hq) hρ
  obtain ⟨c, hcp, hcl⟩ := hq.speed_lower d hb hρ (hl q hq)
  obtain ⟨z, hz, hreach, _⟩ := clock_solution hc' hp hd' c hcp hcl
  rw [curve_zero, hq₀] at hz
  refine ⟨⟨z, hz⟩, fun v hv s hs => ?_⟩
  obtain ⟨t, ht, he⟩ := hreach s hs
  have hr : ρ ≤ ‖ρ • y‖ * b := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_assoc]
    exact le_mul_of_one_le_right hρ.le ((div_le_iff₀ hbp).mp (hunit y hy).1)
  rw [hv.unique hz hf hs, he, curve_norm R hρ]
  calc
    _ ≤ ρ * exp L * b := mul_le_mul (radius_le hρ (hl q hq t ht)) (hunit _ (hq.1 t)).2
      (norm_nonneg _) (by positivity)
    _ ≤ (‖ρ • y‖ * b) * exp L * b := by gcongr
    _ = _ := by ring

theorem radial_necessary (hf : LocallyLipschitz f) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (hM : Continuous M) (hb : ∀ x, μ x = 1 → 1/4 ≤ M x ∧ M x ≤ 9/4)
    (hF : ∀ x, μ x = 1 → f x = M x • (T x + R x • x))
    (hunit : ∃ b : ℝ, 1 ≤ b ∧ ∀ x, μ x = 1 → 1/b ≤ ‖x‖ ∧ ‖x‖ ≤ b)
    (hc : ∀ q, Angular μ T q → Continuous (fun t => R (q t))) :
    ODE.LS f → ∃ L : ℝ, ∀ q, Angular μ T q → ∀ t, 0 ≤ t →
      (∫ s in (0:ℝ)..t, R (q s)) ≤ L := by
  obtain ⟨b, hpos, hu⟩ := hunit
  have hbp := zero_lt_one.trans_le hpos
  intro hls
  obtain ⟨δ, hδ, hsmall⟩ := hls 1 one_pos
  let ρ := δ / (2*b)
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨log (b / ρ), fun q hq t ht => ?_⟩
  have hx : ‖curve R ρ q 0‖ < δ := by
    rw [curve_zero, norm_smul, Real.norm_of_nonneg hρ.le]
    refine (mul_le_mul_of_nonneg_left (hu _ (hq.1 0)).2 hρ.le).trans_lt ?_
    unfold ρ
    field_simp
    linarith
  obtain ⟨⟨z, hz⟩, hbound⟩ := hsmall _ hx
  obtain ⟨hc', hp, hd'⟩ := hq.timing hh hd hM hb hF (hc q hq) hρ
  obtain ⟨s, hs, he⟩ := clock_agree hc' hp hd' hf hz t ht
  have hy := hbound z hz s hs
  rw [he, curve_norm R hρ] at hy
  have hr := (mul_le_mul_of_nonneg_left (hu _ (hq.1 t)).1 (radius_pos R hρ q t).le).trans
    hy.le
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hbp, one_mul, radius, mul_comm] at hr
  exact (le_log_iff_exp_le (div_pos hbp hρ)).mpr ((le_div_iff₀ hρ).mpr hr)

theorem radial_iff (hf : LocallyLipschitz f) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (hM : Continuous M) (hb : ∀ x, μ x = 1 → 1/4 ≤ M x ∧ M x ≤ 9/4)
    (hF : ∀ x, μ x = 1 → f x = M x • (T x + R x • x))
    (hunit : ∃ b : ℝ, 1 ≤ b ∧ ∀ x, μ x = 1 → 1/b ≤ ‖x‖ ∧ ‖x‖ ≤ b)
    (hscale : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∃ y, μ y = 1 ∧ x = r • y)
    (hex : ∀ x, μ x = 1 → ∃ q, Angular μ T q ∧ q 0 = x)
    (hc : ∀ q, Angular μ T q → Continuous (fun t => R (q t))) :
    ODE.LS f ↔ ∃ L : ℝ, ∀ q, Angular μ T q → ∀ t, 0 ≤ t →
      (∫ s in (0:ℝ)..t, R (q s)) ≤ L := by
  obtain ⟨b, hpos, hu⟩ := hunit
  have hbp := zero_lt_one.trans_le hpos
  refine ⟨radial_necessary hf hh hd hM hb hF ⟨b,hpos,hu⟩ hc,?_⟩
  rintro ⟨L, hl⟩ ε hε
  have hk : 0 < b * exp L * b := by positivity
  refine ⟨ε / (b * exp L * b), div_pos hε hk, fun x hx => ?_⟩
  obtain ⟨hex', hbound⟩ := radial_forward hf hh hd hM hb hF hpos hu hscale hex hc hl x
  exact ⟨hex', fun z hz t ht => (hbound z hz t ht).trans_lt ((lt_div_iff₀ hk).mp hx)⟩

end Stability.Uniform
