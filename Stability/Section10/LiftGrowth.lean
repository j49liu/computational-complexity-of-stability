import Stability.Section10.CenteredDynamics

/-! # Uniform vector estimates for the actual polynomial perturbation -/
noncomputable section
namespace Stability.Moments.Polynomial
open Plane Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

def bound (D : ℕ) (f : ι → Poly ι) : ℝ := (∑ i, mass (f i)) * 2^D

omit [DecidableEq ι] in
theorem bound_nonneg (D : ℕ) (f : ι → Poly ι) : 0 ≤ bound D f :=
  mul_nonneg (Finset.sum_nonneg fun i _ => mass_nonneg (f i)) (by positivity)

variable {f : ι → Poly ι}

theorem estimate (hf : ∀ i, (f i).totalDegree ≤ D) (z : Space ι D) :
    ‖(diagonal (value f) z).1 - original f z.1‖ ≤
      bound D f * ‖z.2‖ * (1 + ‖z.1‖^(D-2)) := by
  have hb := bound_nonneg D f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h : mass (f i) ≤ ∑ j, mass (f j) :=
    Finset.single_le_sum (f := fun j => mass (f j)) (fun _ _ => mass_nonneg _) (Finset.mem_univ i)
  refine (perturbation z (f i) (hf i)).trans ?_
  unfold bound
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem growth (hf : ∀ i, (f i).totalDegree ≤ D) (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Space ι D, ‖z.2‖ ≤ M →
      ‖(diagonal (value f) z).1 - original f z.1‖ ≤ K*(1 + ‖z.1‖^(D-2)) := by
  have hb := bound_nonneg D f
  refine ⟨bound D f * M,by positivity,fun z hz => (estimate hf z).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hb) (by positivity)

theorem decay (hf : ∀ i, (f i).totalDegree ≤ D) {z : ℝ → Space ι D} {z₀ : Space ι D}
    (h : ODE.Solves (diagonal (value f)) z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    ‖(z t).2‖ ≤ exp (-2*t) * ‖z₀.2‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro m
  rw [(centered hf).coordinates h m ht,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (rate_ge m)) ht)) (norm_le_pi_norm _ _) (norm_nonneg _) (exp_pos _).le

theorem along (hf : ∀ i, (f i).totalDegree ≤ D) {z : ℝ → Space ι D} {z₀ : Space ι D}
    (h : ODE.Solves (diagonal (value f)) z₀ z) {t : ℝ} (ht : 0 ≤ t) :
    ‖(diagonal (value f) (z t)).1 - original f (z t).1‖ ≤
      bound D f * (exp (-2*t) * ‖z₀.2‖) * (1 + ‖(z t).1‖^(D-2)) :=
  (estimate hf (z t)).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (decay hf h ht) (bound_nonneg D f)) (by positivity)

end Stability.Moments.Polynomial
