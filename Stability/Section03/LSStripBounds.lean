import Stability.Section03.LSStripFlow

/-! The pulse field is smooth in both lifted angles and bounded
uniformly in the second coordinate on every bounded radial strip. -/
noncomputable section
namespace Stability.Pulses.Word
open Filter Topology Stability.Pulses.Lie Real Set Rows

def perturbed (w : List Letter) (H N e : ℕ) (t : Time) (q : Perturbation) (p : ℝ × State) :=
  driven w center H N ⟨e,t,p.2⟩ p.1 (q t p.1 p.2)

theorem kernel_smooth {T : ℝ} (ht : 0 < T) (N : ℕ) (α : ℝ) :
    ContDiff ℝ 1 (kernel T N α) := by
  unfold kernel
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro θ
  obtain ⟨hp,hu⟩ := rho_mem (N := N) ht
  apply ne_of_gt
  nlinarith [mul_le_of_le_one_right hp.le (cos_le_one (θ-α)),
    sq_pos_of_ne_zero (sub_ne_zero.mpr hu.ne')]

theorem angular_smooth (w : List Letter) (H N e : ℕ) (t : Time) {q : Perturbation}
    (hq : ContDiff ℝ 1 (fun p : ℝ × State => q t p.1 p.2)) :
    ContDiff ℝ 1 (perturbed w H N e t q) := by
  apply (hq.prodMk contDiff_const).add
  apply ContDiff.sum
  intro i _
  apply ((kernel_smooth t.property N (center i)).comp contDiff_fst).smul
  change ContDiff ℝ 1 (fun p : ℝ × State => (w.get i).speed e t ((t:ℝ)^H)⁻¹ •
    (w.get i).k.field p.2)
  cases (w.get i).k <;> simp only [Kind.field] <;> fun_prop

theorem kind_bound (k : Kind) {R : ℝ} (hr : 1 ≤ R) {u : State} (hu : |u.1| ≤ R) :
    ‖k.field u‖ ≤ R^2 := by
  have h₁ : R ≤ R^2 := by nlinarith
  have h₂ : |u.1|^2 ≤ R^2 := pow_le_pow_left₀ (abs_nonneg _) hu _
  cases k <;> simp only [Kind.field,Prod.norm_def,Real.norm_eq_abs,abs_zero,
    abs_one,abs_pow,max_le_iff] <;>
    constructor <;> first | exact sq_nonneg _ | linarith [abs_sin_le_one u.2,abs_cos_le_one u.2]

theorem angular_strip (w : List Letter) (H N e : ℕ) (t : Time) {q : Perturbation}
    {R : ℝ} (hr : 1 ≤ R) (hq : ∀ s (u : State), |u.1| ≤ R → |q t s u| ≤ ((t:ℝ)^N)⁻¹) :
    ∃ M : ℝ, ∀ s (u : State), |u.1| ≤ R → ‖perturbed w H N e t q (s,u)‖ ≤ M := by
  let k (i : Fin w.length) := |(w.get i).speed e t ((t:ℝ)^H)⁻¹|
  refine ⟨((t:ℝ)^N)⁻¹ + ∑ i, (1+2*(t:ℝ)^N)*(k i * R^2),fun s u hu => ?_⟩
  apply (norm_add_le _ _).trans
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
  · simpa [Prod.norm_def,Real.norm_eq_abs] using hq s u hu
  change ‖kernel t N (center i) s • ((w.get i).speed e t ((t:ℝ)^H)⁻¹ •
    (w.get i).k.field u)‖ ≤ _
  have ht := t.property
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (kernel_pos ht)]
  exact mul_le_mul (kernel_bound ht le_rfl N _ _)
    (mul_le_mul_of_nonneg_left (kind_bound _ hr hu) (abs_nonneg _)) (by positivity) (by positivity)

end Stability.Pulses.Word
