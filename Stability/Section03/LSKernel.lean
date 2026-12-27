import Mathlib

/-! The rational clock kernel in Lemma 3.4. Each operation receives
exactly one turn of time. The tail estimate holds uniformly at every
point in the complement of its open time slot. -/
noncomputable section
namespace Stability.Pulses
open Real Set Metric InnerProductSpace

def rho (T : ℝ) (N : ℕ) := T^N/(1+T^N)
def kernel (T : ℝ) (N : ℕ) (α θ : ℝ) :=
  let r := rho T N
  (1-r^2)/(1-2*r*cos (θ-α)+r^2)

variable {T α θ : ℝ} {N : ℕ}

theorem rho_mem (hT : 0 < T) : rho T N ∈ Ioo (0:ℝ) 1 := by
  unfold rho
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem kernel_pos (hT : 0 < T) : 0 < kernel T N α θ := by
  obtain ⟨hp,hu⟩ := rho_mem (N := N) hT
  apply div_pos
  · nlinarith
  · nlinarith [mul_le_of_le_one_right hp.le (cos_le_one (θ-α)), sq_pos_of_ne_zero
      (sub_ne_zero.mpr hu.ne')]

theorem kernel_continuous (hT : 0 < T) (N : ℕ) (α : ℝ) :
    Continuous (kernel T N α) := by
  unfold kernel
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro θ
  obtain ⟨hp,hu⟩ := rho_mem (N := N) hT
  apply ne_of_gt
  nlinarith [mul_le_of_le_one_right hp.le (cos_le_one (θ-α)), sq_pos_of_ne_zero
    (sub_ne_zero.mpr hu.ne')]

private theorem poisson_eq (hT : 0 < T) :
    poissonKernel 0 (circleMap 0 (rho T N) α) (circleMap 0 1 θ) = kernel T N α θ := by
  have hr := (rho_mem (N := N) hT).1
  simp only [poissonKernel_def,sub_zero,norm_circleMap_zero,abs_one,one_pow,
    abs_of_pos hr, kernel]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, conj_circleMap_zero,
    circleMap_zero_mul, circleMap_zero_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,norm_circleMap_zero,norm_circleMap_zero,
    abs_of_pos hr,abs_one,sub_eq_add_neg θ]
  ring

theorem kernel_integral (hT : 0 < T) (N : ℕ) (α : ℝ) :
    (∫ θ in 0..2*π, kernel T N α θ) = 2*π := by
  have hw : circleMap 0 (rho T N) α ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right,norm_circleMap_zero,abs_of_pos (rho_mem hT).1]
    exact (rho_mem hT).2
  have hf : HarmonicOnNhd (fun _ : ℂ => (1:ℝ)) (closedBall (0:ℂ) 1) :=
    harmonicOnNhd_const 1
  have h := hf.circleAverage_poissonKernel_smul hw
  simp only [Real.circleAverage_def,Pi.mul_apply,smul_eq_mul,mul_one,poisson_eq hT] at h
  exact ((inv_mul_eq_one₀ two_pi_pos.ne').mp h).symm

/-- The denominator after clearing the two powers of 1 + T^N is
everywhere positive, even at the peak of the pulse. -/
theorem kernel_clear (hT : 0 < T) (N : ℕ) (α θ : ℝ) :
    kernel T N α θ =
      (1+2*T^N)/(1 + 2*T^N*(1+T^N)*(1 - cos (θ-α))) := by
  unfold kernel rho
  dsimp only
  have h : 0 < 1 + T^N := by positivity
  field_simp
  ring_nf

theorem kernel_le (hT : 0 < T) {δ : ℝ} (hδ : 0 < δ)
    (hv : δ ≤ 1 - cos (θ-α)) (N : ℕ) :
    kernel T N α θ ≤ (1/δ)/T^N := by
  rw [kernel_clear hT]
  have hpos : 0 < 1 - cos (θ-α) := hδ.trans_le hv
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*T^N*(1+T^N) by positivity),
    show 0 < T^N*δ by positivity]

theorem kernel_tail {l u : ℝ} (hl : 0 < l) (hl' : l < α)
    (hu' : α < u) (hu : u < 2 * π) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ ∈ Icc 0 (2 * π) \ Ioo l u,
      ∀ T : ℝ, 0 < T → ∀ N, kernel T N α θ ≤ C/T^N := by
  let f := fun θ : ℝ => 1 - cos (θ-α)
  have hcompact := (isCompact_Icc (a := (0:ℝ)) (b := 2*π)).diff (t := Ioo l u) isOpen_Ioo
  have hn : (Icc 0 (2 * π) \ Ioo l u).Nonempty :=
    ⟨0,⟨le_rfl,two_pi_pos.le⟩,fun h => hl.not_ge h.1.le⟩
  obtain ⟨θ,hθ,hm⟩ := hcompact.exists_isMinOn hn (f := f) (by unfold f; fun_prop)
  have hpos : 0 < f θ := by
    apply sub_pos.mpr
    apply lt_of_le_of_ne (cos_le_one _)
    rw [ne_eq,Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1.1]) (by linarith [hθ.1.2]),
      sub_eq_zero]
    intro h
    exact hθ.2 ⟨by linarith,by linarith⟩
  exact ⟨1/f θ, by positivity, fun _ hs _ ht n => kernel_le ht hpos (hm hs) n⟩


theorem kernel_turn (hT : 0 < T) (N : ℕ) (α t : ℝ) :
    (∫ θ in t..t + 2 * π, kernel T N α θ) = 2*π := by
  have hp : Function.Periodic (kernel T N α) (2 * π) := by
    intro θ
    simp [kernel,add_sub_right_comm,cos_add_two_pi]
  rw [hp.intervalIntegral_add_eq t 0,zero_add,kernel_integral hT]

end Stability.Pulses
