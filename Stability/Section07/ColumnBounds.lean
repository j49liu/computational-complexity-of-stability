import Stability.Section07.ColumnIdentity

/-! A single rational damping constant works for all specializations,
all exponents of the damping term, and both parities. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Finset

variable {l J : ℕ}

namespace Columns

variable (C : Columns l J)

open Set Metric

theorem unit_le (x : E) : ‖unit x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx,unit]
  have hr := radius_pos hx
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  exact (inv_mul_le_iff₀ hr).mpr (by rw [mul_one]; exact norm_le_radius x)

theorem parameter_le (m e : ℕ) : val (Parameter.code m e) ∈ Icc (0:ℝ) 1 := by
  rw [Parameter.value]
  have hb : 1 ≤ Parameter.base := by unfold Parameter.base; linarith [Real.sqrt_nonneg 2]
  have h : 1 ≤ (Parameter.base ^ m) ^ (e+1) := one_le_pow₀ (one_le_pow₀ hb)
  have hp := zero_lt_one.trans_le h
  exact ⟨by positivity,one_div_le_one_div_of_le one_pos
    (h.trans (le_add_of_nonneg_right (by positivity))) |>.trans (by norm_num)⟩

theorem compact_bound {V : Type} [NormedAddCommGroup V] {F : ℝ → E → V}
    (hc : Continuous (Function.uncurry F)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ x, ‖F a (unit x)‖ ≤ M := by
  obtain ⟨M,hM⟩ := ((isCompact_Icc.prod (isCompact_closedBall (0:E) 1) :
    IsCompact (Icc (0:ℝ) 1 ×ˢ closedBall (0:E) 1)).image hc).isBounded.exists_norm_le
  exact ⟨max M 0,le_max_right _ _,fun a ha x => le_max_of_le_left
    (hM _ ⟨(a,unit x),⟨ha,by simpa using unit_le x⟩,rfl⟩)⟩

theorem ambient_bound :
    ∃ M : ℝ, ∀ a ∈ Icc (0:ℝ) 1, ∀ x, radius x ≤ 1 → ‖C.ambient a x‖ ≤ M := by
  choose b hb h using fun j => compact_bound (C.column j).continuous
  refine ⟨∑ j ∈ range (4*J+1), b j, fun a ha x hx => ?_⟩
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (Real.sqrt_nonneg _) hx))).trans (h j a ha x)

theorem rate_bound :
    ∃ M : ℝ, ∀ a ∈ Icc (0:ℝ) 1, ∀ x, |C.rate a x| ≤ M * max 1 ((radius x^2)^(4*J)) := by
  choose b hb h using fun j => compact_bound (C.scalar j).continuous
  refine ⟨∑ j ∈ range (4*J+1), b j, fun a ha x => ?_⟩
  rw [rate,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hpow : (radius x^2)^j ≤ max 1 ((radius x^2)^(4*J)) := by
    rcases le_total (radius x^2) 1 with hl|hl
    · exact le_max_of_le_left (pow_le_one₀ (sq_nonneg _) hl)
    exact le_max_of_le_right (pow_le_pow_right₀ hl (Nat.le_of_lt_succ (mem_range.mp hj)))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (radius x^2)^j),mul_comm]
  exact mul_le_mul (h j a ha x) hpow (by positivity) (hb j)

def Damps (γ : ℚ) :=
  0 < (γ:ℝ) ∧ ∀ a ∈ Icc (0:ℝ) 1, ∀ x,
    |C.rate a x| ≤ (γ:ℝ)/2 * max 1 ((radius x^2)^(4*J))

theorem damping : ∃ γ : ℚ, 1 ≤ γ ∧ C.Damps γ := by
  obtain ⟨M,h⟩ := C.rate_bound
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (2*M))
  have hm' := (le_max_left _ _).trans hm.le
  refine ⟨m,by exact_mod_cast hm',by push_cast; linarith,?_⟩
  intro a ha x
  refine (h a ha x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  push_cast
  linarith [le_max_right (1:ℝ) (2*M)]

theorem cont_off_zero (a : ℝ) : ContinuousOn (C.ambient a) {x | x ≠ 0} := by
  have hu : ContinuousOn unit {x | x ≠ 0} :=
    (radius_cont.continuousOn.inv₀ fun _ h => (radius_pos h).ne').smul continuousOn_id
  apply continuousOn_finsetSum
  intro j _
  exact ((radius_cont.continuousOn.pow 2).pow j).smul
    ((C.column j).continuous.comp_continuousOn (continuousOn_const.prodMk hu))

end Columns
end Stability.Radial.Lift
