import Stability.AppendixC.SlitPrimitive

/-! # Lemma C.3. A small particular solution on the slit disc

We first solve the equation on the entire logarithmic plane. The branch
log(-ζ)+πi places the cut on the positive ray. Its two boundary values
are evaluated separately at heights zero and 2π on the cover. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open Complex (I)
variable {p q u θ : ℝ} {F U J : ℂ → ℂ}

def logPoint (u θ : ℝ) : ℂ := (u:ℂ) + (θ:ℂ)*I
def branch (z : ℂ) := Complex.log (-z) + (π:ℂ)*I
def affine (p q : ℝ) (F : ℂ → ℂ) (z w : ℂ) :=
  ((p + (strength q:ℂ) / z) * w + ((1-q:ℝ):ℂ) * (1 - I * F z)) / z

@[simp] theorem logPoint_re (u θ : ℝ) : (logPoint u θ).re = u := by simp [logPoint]
@[simp] theorem logPoint_im (u θ : ℝ) : (logPoint u θ).im = θ := by simp [logPoint]
@[simp] theorem re_im (z : ℂ) : logPoint z.re z.im = z := Complex.re_add_im z

def OnStrip (q : ℝ) (U : ℂ → ℂ) :=
  ∀ u, exp u ≤ 4*q^4 → ∀ θ ∈ Icc 0 (2*π), ‖U (logPoint u θ)‖ ≤ 10*q

theorem onStrip (h : Small p q) (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1)
    (hf : Differentiable ℂ F) (hJ : ∀ w, HasDerivAt J (kernel p q F w) w)
    (hr : ∀ u, exp u ≤ 4*q^4 → ‖H p q (ray u) * J (ray u)‖ ≤ 12*q^2) :
    OnStrip q (fun z => H p q z * J z) := by
  intro u hu θ hθ
  rcases le_total π θ with hθ'|hθ'
  · have he : logPoint u θ = chart u 1 (θ-π) := by
      unfold logPoint chart
      rw [show π + 1*(θ-π) = θ by ring]
    rw [he]
    exact strip_bound h hF hf hJ hu (Or.inl rfl)
      ⟨sub_nonneg.mpr hθ',by linarith [hθ.2]⟩ (hr _ hu)
  have he : logPoint u θ = chart u (-1) (π-θ) := by
    unfold logPoint chart
    rw [show π + -1*(π-θ) = θ by ring]
  rw [he]
  exact strip_bound h hF hf hJ hu (Or.inr rfl)
    ⟨sub_nonneg.mpr hθ',by linarith [hθ.1]⟩ (hr _ hu)

structure Cover (p q : ℝ) (F U : ℂ → ℂ) : Prop where
  deriv : ∀ w, HasDerivAt U
    ((p + (strength q:ℂ)*Complex.exp (-w)) * U w + forcing q F w) w
  bound : OnStrip q U

theorem particular (h : Small p q) (hf : Differentiable ℂ F)
    (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) : ∃ U, Cover p q F U := by
  obtain ⟨J,hJ,hr⟩ := small_primitive h hF hf
  exact ⟨_,solution hJ,onStrip h hF hf hJ hr⟩

theorem branch_exp (hθ : θ ∈ Ioo 0 (2*π)) :
    branch (Complex.exp (logPoint u θ)) = logPoint u θ := by
  let w := logPoint u θ - (π:ℂ)*I
  have hwi : w.im = θ-π := by simp [w]
  have he : -Complex.exp (logPoint u θ) = Complex.exp w := by
    rw [show w = _ from rfl,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg,div_one]
  rw [branch,he,Complex.log_exp (by linarith [hθ.1]) (by linarith [hθ.2])]
  exact sub_add_cancel _ _

theorem exp_branch {z : ℂ} (hz : z ≠ 0) : Complex.exp (branch z) = z := by
  rw [branch,Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr hz),Complex.exp_pi_mul_I]
  ring

theorem branch_deriv {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt branch z⁻¹ z := by
  have h := ((Complex.hasDerivAt_log hz).comp z (hasDerivAt_id' z).neg).add_const ((π:ℂ)*I)
  simpa only [branch,Function.comp_def,Pi.neg_apply,inv_neg,neg_mul_neg,mul_one] using! h

theorem Cover.branch_deriv (h : Cover p q F U) {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    HasDerivAt (U ∘ branch) (affine p q F z (U (branch z))) z := by
  have hn : z ≠ 0 := neg_ne_zero.mp (Complex.slitPlane_ne_zero hz)
  have hd := (h.deriv (branch z)).comp z (Slit.branch_deriv hz)
  simpa only [affine,forcing,Complex.exp_neg,exp_branch hn,div_eq_mul_inv] using hd

theorem Cover.bound_branch (h : Cover p q F U) {z : ℂ} (hz : z ≠ 0)
    (hr : ‖z‖ ≤ 4*q^4) : ‖U (branch z)‖ ≤ 10*q := by
  have hi : (branch z).im ∈ Icc 0 (2*π) := by
    simp only [branch,Complex.add_im,Complex.log_im,Complex.mul_I_im,Complex.ofReal_re,mem_Icc]
    constructor <;> linarith [Complex.neg_pi_lt_arg (-z),Complex.arg_le_pi (-z)]
  have he : exp (branch z).re ≤ 4*q^4 := by
    rw [← Complex.norm_exp,exp_branch hz]
    exact hr
  simpa only [re_im] using h.bound _ he _ hi

theorem Cover.continuous (h : Cover p q F U) : Continuous U :=
  continuous_iff_continuousAt.mpr (fun w => (h.deriv w).continuousAt)

theorem Cover.cut (h : Cover p q F U) (u : ℝ) :
    Tendsto (fun θ => U (branch (Complex.exp (logPoint u θ)))) (𝓝[>] 0)
      (𝓝 (U (logPoint u 0))) ∧
    Tendsto (fun θ => U (branch (Complex.exp (logPoint u θ)))) (𝓝[<] (2*π))
      (𝓝 (U (logPoint u (2*π)))) := by
  have hc : Continuous (fun θ => U (logPoint u θ)) :=
    h.continuous.comp (by unfold logPoint; fun_prop)
  constructor
  · refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 2*π by positivity))] with θ hp hl
    rw [branch_exp (show θ ∈ Ioo 0 (2*π) from ⟨hp,hl⟩)]
  refine ((hc.tendsto (2*π)).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (0:ℝ) < 2*π by positivity))] with θ hl hp
  rw [branch_exp (show θ ∈ Ioo 0 (2*π) from ⟨hp,hl⟩)]

/-- Lemma C.3 for the forcing in the manuscript. The branch solves the
affine equation off the positive ray. At every radius the angular
limits at the two banks of the cut satisfy the very same bound. -/
theorem one_turn (h : Small p q) (hf : Differentiable ℂ F)
    (hF : ∀ z, ‖z‖ ≤ 1 → ‖F z‖ ≤ 1) :
    ∃ W : ℂ → ℂ,
      (∀ z, -z ∈ Complex.slitPlane → HasDerivAt W (affine p q F z (W z)) z) ∧
      (∀ z, z ≠ 0 → ‖z‖ ≤ 4*q^4 → ‖W z‖ ≤ 10*q) ∧
      ∀ r : ℝ, 0 < r → r ≤ 4*q^4 → ∃ l₀ l₁ : ℂ, ‖l₀‖ ≤ 10*q ∧ ‖l₁‖ ≤ 10*q ∧
        Tendsto (fun θ : ℝ => W (r * Complex.exp (θ * I))) (𝓝[>] 0) (𝓝 l₀) ∧
        Tendsto (fun θ : ℝ => W (r * Complex.exp (θ * I))) (𝓝[<] (2*π)) (𝓝 l₁) := by
  obtain ⟨U,hu⟩ := particular h hf hF
  refine ⟨U ∘ branch,fun z hz => hu.branch_deriv hz,fun z hz hr => hu.bound_branch hz hr,
    fun r hr hr' => ?_⟩
  have hb := hu.bound (log r) (by rwa [exp_log hr])
  have hθ : (0:ℝ) ≤ 2*π := by positivity
  refine ⟨_,_,hb 0 (left_mem_Icc.mpr hθ),hb (2*π) (right_mem_Icc.mpr hθ),?_⟩
  simpa only [logPoint,Complex.exp_add,← Complex.ofReal_exp,exp_log hr,Function.comp_apply]
    using hu.cut (log r)

end Stability.Slit
