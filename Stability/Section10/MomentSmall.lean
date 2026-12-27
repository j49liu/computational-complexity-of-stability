import Stability.Section10.MomentCutoff

/-! # Small Lipschitz constant after cutoff

A scaled bump has Lipschitz constant proportional to the reciprocal
of its support radius. The vanishing of the field at the origin
cancels this factor. Its vanishing derivative permits any positive
Lipschitz constant for the truncated field. -/
noncomputable section
namespace Stability.Moments.Polynomial
open Metric
open scoped NNReal Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem scaled_bumps :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∃ b : ContDiffBump (0 : E),
      b.rOut = R ∧ ∀ x y, ‖b x - b y‖ * R ≤ C * ‖x - y‖ := by
  let a : ContDiffBump (0 : E) := ⟨1,2,zero_lt_one,one_lt_two⟩
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport a.hasCompactSupport
    (a.contDiff : ContDiff ℝ 1 a) one_ne_zero
  refine ⟨2 * (L : ℝ),by positivity,fun R hR => ?_⟩
  let b : ContDiffBump (0 : E) := ⟨R/2,R,half_pos hR,half_lt_self hR⟩
  have he (x : E) : b x = a ((R/2)⁻¹ • x) := by
    have hratio : R / (R/2) = 2 := by field_simp
    simp [ContDiffBump.apply,b,a,hratio]
  refine ⟨b,rfl,fun x y => ?_⟩
  rw [he,he]
  refine (mul_le_mul_of_nonneg_right (hL.norm_sub_le _ _) hR.le).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (R/2)⁻¹)]
  apply le_of_eq
  field_simp

theorem cutoff_estimate {f : E → E} (h₀ : f 0 = 0)
    (b : ContDiffBump (0 : E)) {C : ℝ}
    (hb : ∀ x y, ‖b x - b y‖ * b.rOut ≤ C * ‖x - y‖)
    {k l : ℝ≥0} (hl : LipschitzOnWith k f (ball 0 b.rOut))
    (hk : (k : ℝ) * (1 + C) ≤ l) : LipschitzWith l (fun x => b x • f x) := by
  have local_bound (x y : E) (hy : y ∈ ball (0 : E) b.rOut) :
      ‖b x • f x - b y • f y‖ ≤ (l : ℝ) * ‖x-y‖ := by
    have hu : ‖f y‖ ≤ (k : ℝ) * b.rOut := by
      have ho := hl.norm_sub_le hy (mem_ball_self b.rOut_pos)
      rw [h₀,sub_zero,sub_zero] at ho
      exact ho.trans (mul_le_mul_of_nonneg_left (by simpa using (mem_ball.mp hy).le) k.2)
    have hv : ‖b x • (f x - f y)‖ ≤ (k : ℝ) * ‖x-y‖ := by
      by_cases hx : x ∈ ball (0 : E) b.rOut
      · rw [norm_smul,Real.norm_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hl.norm_sub_le hx hy)
      · rw [b.zero_of_le_dist (le_of_not_gt hx),zero_smul,norm_zero]
        positivity
    have hw : ‖(b x - b y) • f y‖ ≤ (k : ℝ) * (C * ‖x-y‖) := by
      rw [norm_smul]
      refine (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb x y) k.2
    calc
      _ = ‖b x • (f x - f y) + (b x - b y) • f y‖ := by rw [smul_sub,sub_smul,sub_add_sub_cancel]
      _ ≤ (k : ℝ) * ‖x-y‖ + k * (C * ‖x-y‖) := (norm_add_le _ _).trans (add_le_add hv hw)
      _ = k * (1 + C) * ‖x-y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (norm_nonneg _)
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  by_cases hy : y ∈ ball (0 : E) b.rOut
  · exact local_bound x y hy
  by_cases hx : x ∈ ball (0 : E) b.rOut
  · rw [norm_sub_rev,norm_sub_rev x]
    exact local_bound y x hx
  rw [b.zero_of_le_dist (le_of_not_gt hx),b.zero_of_le_dist (le_of_not_gt hy),
    zero_smul,zero_smul,sub_self,norm_zero]
  positivity


theorem small_bump {f : E → E} (hf : ContDiffAt ℝ 1 f 0) (h₀ : f 0 = 0)
    (hd : HasFDerivAt (𝕜 := ℝ) f 0 0) {l : ℝ≥0} (hl : 0 < l) :
    ∃ b : ContDiffBump (0 : E), LipschitzWith l (fun x => b x • f x) := by
  obtain ⟨C,hC,hb⟩ := scaled_bumps (E := E)
  have hpos : 0 < 1 + C := by positivity
  let k : ℝ≥0 := ⟨(l : ℝ) / (1 + C),by positivity⟩
  have hk : ‖fderiv ℝ f 0‖₊ < k := by
    rw [hd.fderiv,nnnorm_zero,← NNReal.coe_lt_coe]
    change 0 < (l : ℝ) / (1 + C)
    exact div_pos (NNReal.coe_pos.mpr hl) hpos
  obtain ⟨S,hS,hL⟩ := hf.exists_lipschitzOnWith_of_nnnorm_lt k hk
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp hS
  obtain ⟨b,hr,he⟩ := hb R hR
  subst R
  refine ⟨b,cutoff_estimate h₀ b he (hL.mono hs) ?_⟩
  exact (div_mul_cancel₀ (l : ℝ) hpos.ne').le

end

variable {ι : Type} [Fintype ι] {f : ι → Poly ι}

theorem reference_lipschitz (h₀ : original f 0 = 0) (hd : HasFDerivAt (𝕜 := ℝ) (original f) 0 0) :
    ∃ (b : ContDiffBump (0 : ι → ℝ)) (l : ℝ≥0), (l : ℝ) < 1 ∧ LipschitzWith l (reference b f) := by
  obtain ⟨b,hb⟩ := small_bump (smooth f).contDiffAt h₀ hd (show (0 : ℝ≥0) < 1/2 by norm_num)
  exact ⟨b,1/2,by norm_num,hb⟩

end Stability.Moments.Polynomial

