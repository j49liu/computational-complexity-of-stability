import Stability.Section08.Clock
import Stability.Section02.Homogeneous

/-! # Physical time along an angular solution

The squared radius need not be the ambient norm squared. Only the
two bounds on the norms of points with unit mass enter the estimates.
We cancel one radial power in the derivative of the clock. -/

noncomputable section
namespace Stability.Uniform
open Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Angular (μ : E → ℝ) (T : E → E) (q : ℝ → E) : Prop :=
  (∀ t, μ (q t) = 1) ∧ ∀ t, HasDerivAt q (T (q t)) t

namespace Angular

def radius (R : E → ℝ) (ρ : ℝ) (q : ℝ → E) (t : ℝ) :=
  ρ * exp (clock (fun s => R (q s)) t)

def curve (R : E → ℝ) (ρ : ℝ) (q : ℝ → E) (t : ℝ) :=
  radius R ρ q t • q t

def speed (d : ℕ) (M R : E → ℝ) (ρ : ℝ) (q : ℝ → E) (t : ℝ) :=
  (M (q t) * radius R ρ q t ^ (d-1))⁻¹

variable {d : ℕ} {f T : E → E} {R M μ : E → ℝ} {ρ L : ℝ} {q : ℝ → E}

@[simp] theorem curve_zero (R : E → ℝ) (ρ : ℝ) (q : ℝ → E) :
    curve R ρ q 0 = ρ • q 0 := by simp [curve, radius]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radius_pos (R : E → ℝ) (hρ : 0 < ρ) (q : ℝ → E) (t : ℝ) :
    0 < radius R ρ q t := mul_pos hρ (exp_pos _)

theorem curve_norm (R : E → ℝ) (hρ : 0 < ρ) (q : ℝ → E) (t : ℝ) :
    ‖curve R ρ q t‖ = radius R ρ q t * ‖q t‖ := by
  rw [curve, norm_smul, Real.norm_of_nonneg (radius_pos R hρ q t).le]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radius_deriv (hc : Continuous (fun s => R (q s))) (ρ t : ℝ) :
    HasDerivAt (radius R ρ q) (radius R ρ q t * R (q t)) t := by
  apply ((clock_deriv hc t).exp.const_mul ρ).congr_deriv
  rw [radius, mul_assoc]

theorem timing (hq : Angular μ T q) (hh : Homogeneous d f) (hd : 1 ≤ d)
    (hM : Continuous M) (hb : ∀ x, μ x = 1 → 1/4 ≤ M x ∧ M x ≤ 9/4)
    (hF : ∀ x, μ x = 1 → f x = M x • (T x + R x • x))
    (hc : Continuous (fun t => R (q t))) (hρ : 0 < ρ) :
    Continuous (speed d M R ρ q) ∧ (∀ t, 0 < speed d M R ρ q t) ∧
    ∀ t, HasDerivAt (curve R ρ q) (speed d M R ρ q t • f (curve R ρ q t)) t := by
  have hp (t : ℝ) : 0 < M (q t) * radius R ρ q t ^ (d-1) :=
    mul_pos (lt_of_lt_of_le (by norm_num) (hb _ (hq.1 t)).1) (pow_pos (radius_pos R hρ q t) _)
  have hqc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq.2 t).continuousAt
  have hrc : Continuous (radius R ρ q) :=
    continuous_iff_continuousAt.mpr fun t => (radius_deriv hc ρ t).continuousAt
  refine ⟨((hM.comp hqc).mul (hrc.pow (d-1))).inv₀ (fun t => (hp t).ne'),
    fun t => inv_pos.mpr (hp t), fun t => ?_⟩
  apply ((radius_deriv hc ρ t).fun_smul (hq.2 t)).congr_deriv
  have he : speed d M R ρ q t * (radius R ρ q t ^ d * M (q t)) = radius R ρ q t := by
    rw [speed, show radius R ρ q t ^ d * M (q t) =
      (M (q t) * radius R ρ q t ^ (d-1)) * radius R ρ q t by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, mul_comm]]
    exact inv_mul_cancel_left₀ (hp t).ne' _
  rw [curve, hh, hF _ (hq.1 t), smul_smul (radius R ρ q t ^ d), smul_smul, he,
    smul_add, smul_smul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem radius_le (hρ : 0 < ρ) {t : ℝ} (h : clock (fun s => R (q s)) t ≤ L) :
    radius R ρ q t ≤ ρ * exp L :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) hρ.le

theorem speed_lower (hq : Angular μ T q) (d : ℕ)
    (hb : ∀ x, μ x = 1 → 1/4 ≤ M x ∧ M x ≤ 9/4)
    (hρ : 0 < ρ) (hl : ∀ t, 0 ≤ t → clock (fun s => R (q s)) t ≤ L) :
    ∃ c > (0 : ℝ), ∀ t, 0 ≤ t → c ≤ speed d M R ρ q t := by
  refine ⟨(9/4 * (ρ * exp L)^(d-1))⁻¹, by positivity, fun t ht => ?_⟩
  have hp : 0 < M (q t) := lt_of_lt_of_le (by norm_num) (hb _ (hq.1 t)).1
  have hr := radius_pos R hρ q t
  exact inv_anti₀ (mul_pos hp (pow_pos hr _)) (mul_le_mul (hb _ (hq.1 t)).2
    (pow_le_pow_left₀ hr.le (radius_le hρ (hl t ht)) _) (pow_pos hr _).le (by norm_num))

end Angular
end Stability.Uniform
