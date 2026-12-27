import Stability.Section08.TensorGradient

/-! # A lower bound for the tangential part of the gradient -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

def normal (y : State n k) := grad y - (4 * penalty y) • y

theorem normal_deriv (y : State n k) :
    fderiv ℝ penalty y (normal y) = sq (grad y) - 16 * penalty y ^ 2 := by
  rw [normal,map_sub,map_smul,smul_eq_mul,euler,← grad_dot,dot_self]
  ring

theorem grad_lower {y : State n k} (hy : sq y = 1) (hw : penalty y ≤ 1/4)
    (hs : 4 * (Fintype.card (Constraint n k) : ℝ) * radiusConst n k * √(penalty y) ≤ 1) :
    penalty y ≤ radiusConst n k * sq (grad y) := by
  have hz := penalty_nonneg y
  rcases hz.eq_or_lt with he | hpos
  · rw [← he]
    exact mul_nonneg radius_pos.le (sq_nonneg' _)
  obtain ⟨p,hp,hh⟩ := near_sq hy hw
  have h := lower_direction hp hh hs
  rw [← grad_dot] at h
  apply le_of_mul_le_mul_right _ hpos
  calc
    penalty y * penalty y = penalty y ^ 2 := by ring
    _ ≤ _ := pow_le_pow_left₀ hz h 2
    _ ≤ _ := dot_cs _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg' _)
    _ = radiusConst n k * sq (grad y) * penalty y := by ring

theorem coercive (n k : ℕ) :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < c ∧
      ∀ y : State n k, sq y = 1 → penalty y ≤ η →
        c * penalty y ≤ fderiv ℝ penalty y (normal y) := by
  let R := radiusConst n k
  let N : ℝ := Fintype.card (Constraint n k)
  have hR : 0 < R := radius_pos
  have hN : 0 < N := by unfold N; positivity
  let a := 1 / (4 * N * R)
  let c := 1 / (2 * R)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  refine ⟨min (1/4) (min (a^2) (c/16)),c,by positivity,min_le_left _ _,hc,?_⟩
  intro y hy hw
  rw [le_min_iff,le_min_iff] at hw
  have hs : 4 * N * R * √(penalty y) ≤ 1 := by
    have hl := sqrt_le_sqrt hw.2.1
    rw [sqrt_sq ha.le] at hl
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4 * N * R)).mp hl
  have hg : 2 * c * penalty y ≤ sq (grad y) := by
    have h : penalty y ≤ R * sq (grad y) := grad_lower hy hw.1 hs
    apply le_of_mul_le_mul_left _ hR
    convert h using 1
    unfold c
    field_simp
  rw [normal_deriv]
  nlinarith [mul_le_mul_of_nonneg_right hw.2.2 (penalty_nonneg y)]

end Stability.Uniform.Tensor

