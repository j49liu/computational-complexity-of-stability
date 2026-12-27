import Mathlib

/-!
The interpolation argument in Scalar.CurveApprox, with variable frequency
gaps and with the factor 2π from the pulse clock. The output error decays
at any prescribed integral power of the initial time.
-/
noncomputable section
namespace Stability.Pulses
open Set Real

def wave (p : ℕ) (t : ℝ) := 2 * π * t * sin (2 * π * t^(p+1))

private theorem phase {a : ℝ} (ha : 1 ≤ a) (p : ℕ) (u : ℝ) :
    ∃ s ∈ Icc a (a + 1 / a^p), sin (2 * π * s^(p+1)) = sin u := by
  have ha₀ : 0 < a := by linarith
  let b := a + 1 / a^p
  have hab : a ≤ b := le_add_of_nonneg_right (by positivity)
  have hinc : a^(p+1) + 1 ≤ b^(p+1) := by
    calc
      _ = a^p * b := by dsimp [b]; rw [pow_succ]; field_simp
      _ ≤ b^p * b := by gcongr
      _ = _ := (pow_succ b p).symm
  obtain ⟨m, ⟨h₁, h₂⟩, -⟩ :=
    existsUnique_add_zsmul_mem_Ico Real.two_pi_pos u (2 * π * a^(p+1))
  have hu : u + m • (2 * π) ∈ Icc (2 * π * a^(p+1)) (2 * π * b^(p+1)) :=
    ⟨h₁, by linarith [mul_le_mul_of_nonneg_left hinc Real.two_pi_pos.le]⟩
  obtain ⟨s, hs, heq⟩ := intermediate_value_Icc hab
    (f := fun x : ℝ => 2 * π * x^(p+1)) (by fun_prop) hu
  refine ⟨s, hs, ?_⟩
  change 2 * π * s^(p+1) = _ at heq
  rw [heq, sin_periodic.zsmul m u]

theorem interpolate {a x : ℝ} (ha : 1 ≤ a) (hx : |x| ≤ a) (p : ℕ) :
    ∃ s ∈ Icc a (a + 1 / a^p), wave p s = x := by
  obtain ⟨s, hs, hs'⟩ := phase ha p (-(π/2))
  obtain ⟨u, hu, hu'⟩ := phase ha p (π/2)
  have hc : Continuous (wave p) := by unfold wave; fun_prop
  apply isPreconnected_Icc.intermediate_value hs hu hc.continuousOn
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  simp only [mem_Icc, wave, hs', hu', sin_neg, sin_pi_div_two, mul_neg, mul_one]
  have hq : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have h₀ : 0 ≤ a := by linarith
  constructor
  · linarith [le_mul_of_one_le_left (h₀.trans hs.1) hq, hs.1]
  · exact (hx₂.trans hu.1).trans (le_mul_of_one_le_left (h₀.trans hu.1) hq)

private theorem powerStep {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : ℕ) :
    b^(p+1) - a^(p+1) ≤ ((p:ℝ)+1) * b^p * (b-a) := by
  have hb := ha.trans hab
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      _ = b * (b^(p+1) - a^(p+1)) + a^(p+1) * (b-a) := by
        rw [pow_succ _ (p+1), pow_succ _ (p+1)]; ring
      _ ≤ b * (((p:ℝ)+1) * b^p * (b-a)) + b^(p+1) * (b-a) := by
        gcongr
      _ = _ := by push_cast; rw [pow_succ]; ring

def coef (p : ℕ) : ℝ := (2*π)^2 * (p + 1) + 2*π

theorem wave_difference {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (p : ℕ) :
    |wave p b - wave p a| ≤ coef p * b^(p+1) * (b-a) := by
  have ha₀ : 0 ≤ a := by linarith
  have hb := ha₀.trans hab
  have hp : a^(p+1) ≤ b^(p+1) := by gcongr
  have hs := Real.abs_sin_sub_sin_le (2 * π * b^(p+1)) (2 * π * a^(p+1))
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos, abs_of_nonneg (sub_nonneg.mpr hp)] at hs
  have hd := hs.trans (mul_le_mul_of_nonneg_left (powerStep ha₀ hab p) Real.two_pi_pos.le)
  have h1 : 1 ≤ b^(p+1) := one_le_pow₀ (ha.trans hab)
  calc
    _ ≤ |2 * π * b * sin (2 * π * b^(p+1)) - 2 * π * b * sin (2 * π * a^(p+1))| +
        |2 * π * b * sin (2 * π * a^(p+1)) - 2 * π * a * sin (2 * π * a^(p+1))| :=
      abs_sub_le _ _ _
    _ = 2 * π * b * |sin (2 * π * b^(p+1)) - sin (2 * π * a^(p+1))| +
        2 * π * (b-a) * |sin (2 * π * a^(p+1))| := by
          rw [← mul_sub, ← sub_mul, ← mul_sub, abs_mul, abs_mul (2 * π * (b-a)),
            abs_of_nonneg (by positivity : 0 ≤ 2 * π * b),
            abs_of_nonneg (mul_nonneg two_pi_pos.le (sub_nonneg.mpr hab))]
    _ ≤ 2 * π * b * (2 * π * (((p:ℝ)+1) * b^p * (b-a))) +
        2 * π * (b-a) * b^(p+1) := by
          have ht := (abs_sin_le_one (2 * π * a^(p+1))).trans h1
          gcongr
    _ = _ := by unfold coef; rw [pow_succ]; ring

private theorem short_step {T a b C : ℝ} {p q d : ℕ} (hi : p + 1 + d ≤ q)
    (hT : 1 ≤ T) (hTa : T ≤ a) (ha : a ≤ T+C) (hC : 1 ≤ C)
    (hb : b ∈ Icc a (a+1/a^q)) :
    |wave p b - wave p a| * T^d ≤ coef q * (C+2)^q := by
  have ha₁ := hT.trans hTa
  have ha₀ : 0 < a := by linarith
  have hT₀ : 0 < T := by linarith
  have hC₀ : 0 < C := by linarith
  have hba := hb.1
  have hb₁ := ha₁.trans hba
  have hb₀ : 0 < b := by linarith
  have hgap : (b-a) * a^q ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by linarith [hb.2])
  have hgap' : (b-a) * T^q ≤ 1 := le_trans (by gcongr) hgap
  have hx : b ≤ T+C+1 := by
    have : (b-a) * 1 ≤ (b-a) * a^q :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ ha₁) (sub_nonneg.mpr hba)
    linarith
  have hy : b ≤ (C+2)*T := by nlinarith
  have hpower : b^(p+1) * T^d ≤ (C+2)^q * T^q := by
    calc
      _ ≤ b^(p+1) * b^d := by gcongr; exact hTa.trans hba
      _ = b^(p+1+d) := by rw [← pow_add]
      _ ≤ b^q := pow_le_pow_right₀ hb₁ hi
      _ ≤ ((C+2)*T)^q := by gcongr
      _ = _ := mul_pow _ _ _
  have hcoef : coef p ≤ coef q := by
    unfold coef
    have : p ≤ q := by omega
    gcongr
  have hpos : 0 ≤ coef q := by unfold coef; positivity
  calc
    _ ≤ (coef p * b^(p+1)*(b-a))*T^d := by
      exact mul_le_mul_of_nonneg_right (wave_difference ha₁ hba p) (by positivity)
    _ = coef p * (b^(p+1)*T^d) * (b-a) := by ring
    _ ≤ coef q * ((C+2)^q*T^q) * (b-a) := by gcongr
    _ = coef q * (C+2)^q * ((b-a)*T^q) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hgap'

variable {ι : Type} [Fintype ι]

private theorem approximate_prefix (d : ℕ) (k : ι → ℕ) (hk : Function.Injective k) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ι → ℝ) (T : ℝ), 1 ≤ T → ‖X‖ ≤ T →
      ∃ t ∈ Icc T (T+C), ∀ i, k i < n → |wave ((d+1)*k i) t - X i| * T^d ≤ C := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun _ T _ _ => ⟨T, ⟨le_rfl, by linarith⟩, ?_⟩⟩
    exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := ih
    have hC₀ : 0 < C := by linarith
    let D := coef ((d+1)*n) * (C+2)^((d+1)*n)
    have hD : 0 ≤ D := by unfold D coef; positivity
    refine ⟨C + 1 + D, by linarith, ?_⟩
    intro X T hT hX
    obtain ⟨a, ⟨hTa, ha⟩, herr⟩ := h X T hT hX
    by_cases hn : ∃ j, k j = n
    · obtain ⟨j, hj⟩ := hn
      have hx : |X j| ≤ a := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm X j).trans (hX.trans hTa)
      obtain ⟨b, hb, heq⟩ := interpolate (hT.trans hTa) hx ((d+1)*n)
      have hba := hb.1
      have hshort : 1 / a^((d+1)*n) ≤ 1 :=
        div_le_self (by norm_num) (one_le_pow₀ (hT.trans hTa))
      refine ⟨b, ⟨hTa.trans hba, by linarith [hb.2]⟩, ?_⟩
      intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with hkn | hkn
      · have hij := hk (hkn.trans hj.symm)
        rw [hij, hj, heq, sub_self, abs_zero, zero_mul]
        linarith
      · have hstep : |wave ((d+1)*k i) b - wave ((d+1)*k i) a| * T^d ≤ D :=
          short_step (by
            rw [show (d+1)*k i + 1 + d = (d+1)*(k i+1) by ring]
            exact Nat.mul_le_mul_left _ hkn) hT hTa ha hC hb
        have hdiff := mul_le_mul_of_nonneg_right
          (abs_sub_le (wave ((d+1)*k i) b) (wave ((d+1)*k i) a) (X i)) (show 0 ≤ T^d from pow_nonneg (by linarith) _)
        rw [add_mul _ _ (T^d)] at hdiff
        linarith [herr i hkn]
    · refine ⟨a, ⟨hTa, by linarith⟩, ?_⟩
      intro i hi
      have : k i < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) (fun he => hn ⟨i, he⟩)
      linarith [herr i this]

/-- Quantitative approximation of a prescribed finite point. The bound holds
already for starting times at least one that dominate the target norm. -/
theorem approximate_waves (d : ℕ) (k : ι → ℕ) (hk : Function.Injective k)
    (N : ℕ) (hN : ∀ i, k i < N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (X : ι → ℝ) (T : ℝ), 1 ≤ T → ‖X‖ ≤ T →
      ∃ t ∈ Icc T (T+C), ‖(fun i => wave ((d+1)*k i) t) - X‖ ≤ C / T^d := by
  obtain ⟨C, hC, h⟩ := approximate_prefix d k hk N
  refine ⟨C, hC, ?_⟩
  intro X T hT hX
  have hT₀ : 0 < T := by linarith
  have hC₀ : 0 < C := by linarith
  obtain ⟨t, ht, herr⟩ := h X T hT hX
  refine ⟨t, ht, (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)⟩
  rw [Real.norm_eq_abs]
  exact (le_div_iff₀ (by positivity)).2 (herr i (hN i))

end Stability.Pulses
