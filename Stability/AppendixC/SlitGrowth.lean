import Stability.AppendixC.SlitSeed

/-! The global growth estimate in the auxiliary time. A strict
choice of C below ρ + 1/ρ makes the vector field point strictly
inwards at both comparison boundaries. -/
noncomputable section
namespace Stability.Slit
open Real Set Filter Topology
open scoped ComplexConjugate
variable {X : Path} {C t : ℝ} {F : ℂ → ℂ}

namespace Orbit
variable (h : Orbit C F X)
include h

theorem negative {ρ : ℝ} (hρ : 1 < ρ) (hc : 0 < C) (hu : C < ρ + 1/ρ)
    (ht : 0 ≤ t) (hs : X.s t ≤ X.q 0 ^ 4 / ρ ∨ ρ*X.q 0 ^ 4 ≤ X.s t) : X.P C t < 0 := by
  have h₀ : 0 < ρ := by linarith
  have hx := h.pos _ ht
  have hd := h.Dpos ht
  have ha : X.u t ≤ 1 := by
    apply (div_le_one hd).mpr
    unfold Path.D Path.A
    linarith [sq_nonneg ‖X.Y t‖,mul_nonneg hx.le (X.L_nonneg t)]
  rw [Path.P,h.q_constant ht]
  by_cases hq : X.q 0 = 0
  · simpa [hq] using (sq_pos_of_pos hx)
  have hp : 0 < X.q 0 ^ 4 := by
    have hq' : 0 ≤ X.q 0 := div_nonneg (mul_nonneg (h.pos _ le_rfl).le
      (X.L_nonneg _)) (h.Dpos le_rfl).le
    exact pow_pos (lt_of_le_of_ne hq' (Ne.symm hq)) _
  have he : X.q 0 ^ 4 / ρ ≤ ρ * X.q 0 ^ 4 := by
    rw [div_le_iff₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ ρ^2 by nlinarith) hp.le]
  have hh : 0 ≤ (X.s t - ρ * X.q 0 ^ 4) * (X.s t - X.q 0 ^ 4 / ρ) := by
    rcases hs with hs|hs
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hs.trans he)) (sub_nonpos.mpr hs)
    exact mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (he.trans hs))
  have hb : C * X.q 0 ^ 4 * X.u t * X.s t < (ρ + 1/ρ) * X.q 0 ^ 4 * X.s t :=
    mul_lt_mul_of_pos_right ((mul_le_of_le_one_right (by positivity) ha).trans_lt
      (mul_lt_mul_of_pos_right hu hp)) hx
  have eq : -(X.q 0 ^ 8) - X.s t ^ 2 + (ρ + 1/ρ) * X.q 0 ^ 4 * X.s t =
      -((X.s t - ρ * X.q 0 ^ 4) * (X.s t - X.q 0 ^ 4 / ρ)) := by
    field_simp
    ring
  linarith


theorem excursion {ρ : ℝ} (hρ : 1 < ρ) (hc : 0 < C) (hu : C < ρ + 1/ρ)
    (ht : 0 ≤ t) : X.s t ≤ ρ^2 * X.s 0 := by
  have h₀ : 0 < ρ := by linarith
  have hp := h.pos 0 le_rfl
  have hle : X.s 0 ≤ ρ^2 * X.s 0 :=
    le_mul_of_one_le_left hp.le (by nlinarith)
  have cap (b : ℝ) (hb : X.s 0 ≤ b) (hside : b ≤ X.q 0 ^ 4 / ρ ∨ ρ*X.q 0 ^ 4 ≤ b) :
      X.s t ≤ b := by
    refine image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t)
      (f := X.s) (f' := fun s => 2 * X.P C s * X.s s) (B := fun _ => b) (B' := fun _ => 0)
      (fun _ hs => (h.s_deriv hs.1).continuousAt.continuousWithinAt)
      (fun _ hs => (h.s_deriv hs.1).hasDerivWithinAt) hb (fun _ => hasDerivAt_const _ _)
      (fun s hs he => ?_) (right_mem_Icc.mpr ht)
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (h.negative hρ hc hu hs.1 (by rw [he]; exact hside))) (h.pos s hs.1)
  rcases le_total (X.s 0) (X.q 0 ^ 4 / ρ) with hs|hs
  · exact (cap _ le_rfl (Or.inl hs)).trans hle
  apply cap _ hle
  exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ h₀).mp hs) h₀.le])

end Orbit
end Stability.Slit
