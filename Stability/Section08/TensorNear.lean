import Stability.Section08.TensorExchange

/-! # A linear distance estimate from the quadratic constraints -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

theorem close_half {a ε : ℝ} (ha : 0 ≤ a) (h : |a^2 - 1/2| ≤ ε) :
    |a - half| ≤ 2 * ε := by
  rw [← half_sq, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg ha half_pos.le)] at h
  nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ a + half by linarith [half_lower])
    (abs_nonneg (a - half))]

theorem choose_sign {a ε : ℝ} (h : |a^2 - 1/2| ≤ ε) :
    ∃ σ : ℝ, σ^2 = 1 ∧ |a - σ * half| ≤ 2 * ε := by
  have hh := close_half (abs_nonneg a) (show |(abs a)^2 - 1/2| ≤ ε by rw [sq_abs]; exact h)
  rcases le_or_gt 0 a with ha|ha
  · exact ⟨1,by norm_num,by simpa [abs_of_nonneg ha] using hh⟩
  · refine ⟨-1,by norm_num,?_⟩
    rw [abs_of_neg ha,← abs_neg (-a - half)] at hh
    convert hh using 2
    ring

theorem normalize {y : State n k} {δ : ℝ} (hy : sq y = 1) (hd : δ ≤ 1/2)
    (h : ∀ i, |rel y i| ≤ δ) :
    ∃ (u : V (Fin n)) (r : ℝ), sq u = 1 ∧ core y = r • u ∧
      |r - half| ≤ 2*δ ∧ |sq (block y) - 1/2| ≤ δ ∧
      ∀ w j i, |u i * block y w - u (w j) * block y (Function.update w j i)| ≤ 2*δ := by
  rw [sq_parts] at hy
  have hh := abs_sub_le_iff.mp (show |sq (core y) - sq (block y)| ≤ δ from h none)
  let r := √(sq (core y))
  have hr : r^2 = sq (core y) := sq_sqrt (sq_nonneg' _)
  have hp : 1/2 ≤ r := by nlinarith [show 0 ≤ r from sqrt_nonneg _]
  have hrp : 0 < r := by linarith
  let u := r⁻¹ • core y
  have he : core y = r • u := by simp [u,smul_smul,hrp.ne']
  refine ⟨u,r,?_,he,close_half hrp.le ?_,?_,?_⟩
  · rw [show u = r⁻¹ • core y from rfl, sq_scale,← hr,inv_pow,inv_mul_cancel₀]
    positivity
  · rw [abs_sub_le_iff]
    constructor <;> linarith
  · rw [abs_sub_le_iff]
    constructor <;> linarith
  intro w j i
  have hew := h (some (w,j,i))
  simp only [rel,he,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sub,abs_mul,abs_of_pos hrp] at hew
  nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg
    (u i * block y w - u (w j) * block y (Function.update w j i)))]

theorem projection {y : State n k} {u : V (Fin n)} {δ : ℝ}
    (hy : sq y = 1) (hu : sq u = 1) (hs : |sq (block y) - 1/2| ≤ δ)
    (h : ∀ w j i, |u i * block y w - u (w j) * block y (Function.update w j i)| ≤ 2*δ) :
    ∃ σ : ℝ, σ^2 = 1 ∧ ∀ w,
      |block y w - σ * half * mono u w| ≤
        (Fintype.card (Word n k) * (k:ℝ) * 2 +
          2*(Fintype.card (Word n k)^2 * (k:ℝ) * 2 + 1)) * δ := by
  let N : ℝ := Fintype.card (Word n k)
  let b := dot (block y) (mono u)
  have hm : sq (mono (k := k) u) = 1 := by rw [sq_mono,hu,one_pow]
  have hz : sq (block y) ≤ 1 := by
    rw [sq_parts] at hy
    linarith [sq_nonneg' (core y)]
  have hp : ∀ w, |block y w - b * mono u w| ≤ N * (k * (2*δ)) := by
    apply project_bound hm
    intro i j
    simpa [mono] using telescope hu h Finset.univ i j (by simp)
  have hb : |b^2 - 1/2| ≤ N * (N * (k * (2*δ))) + δ := by
    apply (abs_sub_le _ (sq (block y)) _).trans
    rw [abs_sub_comm (b^2)]
    exact add_le_add (dot_sq_bound hz hp) hs
  obtain ⟨σ, hσ, hb'⟩ := choose_sign hb
  refine ⟨σ, hσ, fun w => (abs_sub_le _ (b * mono u w) _).trans ?_⟩
  rw [← sub_mul,abs_mul]
  have hl := (mul_le_of_le_one_right (abs_nonneg (b - σ * half))
    (abs_le_unit hm.le w)).trans hb'
  apply (add_le_add (hp w) hl).trans
  dsimp [N]
  exact le_of_eq (by ring)

def distanceConst (n k : ℕ) : ℝ :=
  2 + (Fintype.card (Word n k) * (k:ℝ) * 2 +
    2*(Fintype.card (Word n k)^2 * (k:ℝ) * 2 + 1))

theorem distanceConst_pos : 0 < distanceConst n k := by unfold distanceConst; positivity

theorem near {y : State n k} (hy : sq y = 1) (hp : penalty y ≤ 1/4) :
    ∃ p ∈ sheet n k, ‖y - p‖ ≤ distanceConst n k * √(penalty y) := by
  have hd := sqrt_nonneg (penalty y)
  have hl : √(penalty y) ≤ 1/2 := by nlinarith [Real.sq_sqrt (penalty_nonneg y)]
  obtain ⟨u,r,hu,he,hr,hb,hw⟩ := normalize hy hl (abs_le_root (rel y))
  obtain ⟨σ,hσ,hp⟩ := projection hy hu hb hw
  refine ⟨lift k σ u, ⟨σ,u,hσ,hu,rfl⟩,
    (pi_norm_le_iff_of_nonneg (mul_nonneg distanceConst_pos.le hd)).mpr ?_⟩
  rintro (i|w) <;> rw [Pi.sub_apply,Real.norm_eq_abs]
  · change |core y i - half * u i| ≤ _
    rw [he,Pi.smul_apply,smul_eq_mul,← sub_mul, abs_mul]
    apply ((mul_le_of_le_one_right (abs_nonneg _) (abs_le_unit hu.le i)).trans hr).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd
  · exact (hp w).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hd)

end Stability.Uniform.Tensor
