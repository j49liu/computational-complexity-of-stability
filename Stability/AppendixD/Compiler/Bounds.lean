import Stability.AppendixD.Compiler.Loss
import Stability.AppendixD.GeneralScaleCompact

/-! # Bounds on a fixed level of the invariant parameter -/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Offsets Clock Clock.Grid Stability.Isolation.Geometry Real
variable {f g : Test} {p : Plan f g} {z : p.Choice} (r : Rows z)
variable {e : ℕ} {σ : ℝ} {x : State}

/-- For an arbitrary interior value of σ the bound can depend on σ.
This suffices for any finite number of turns at a fixed parameter. -/
theorem fixed_loss (hu : σ < z.limit e) (hs : 0 < σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, s (z.limit e) x = σ → σ^(q p) / r.D e x ≤ K := by
  obtain ⟨C,hC,hd⟩ := Factors.lower_sharp z e
  have hc := hs.trans hu
  let m := (1-σ/z.limit e)/4
  have hm : 0 < m := div_pos (sub_pos.mpr ((div_lt_one hc).mpr hu)) (by norm_num)
  refine ⟨σ^(q p) / (m^r.k * (C*σ^(2*p.K))),by positivity,fun x hx => ?_⟩
  obtain ⟨hz,hw⟩ := off_axes (hx.trans_lt hu)
  obtain ⟨t,u,he⟩ := point_cover x
  change doubledPoint _ _ _ _ = x at he
  have he' := r.d_eq e _ _ t u (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hw)
  dsimp only at he'
  rw [he,← Plan.Choice.limit,hx] at he'
  have ha : mask x = m := by
    unfold m mask
    rw [← hx,s,mul_div_cancel_left₀ _ hc.ne']
    ring
  rw [he',ha]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (hd σ hs hu.le t u) (by positivity))


theorem radial_le (hs : 0 < s (z.limit e) x) (hu : s (z.limit e) x < z.limit e) :
    r.L e x ≤ r.D e x * z.A := by
  obtain ⟨hz,hw⟩ := off_axes hu
  obtain ⟨t,u,he⟩ := point_cover x
  change doubledPoint _ _ _ _ = x at he
  have he' := r.cos_eq e (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hw) t u
  rw [he] at he'
  rw [he']
  apply mul_le_mul_of_nonneg_left _ (r.interior e x hz hw hs).le
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (z.bound _)

theorem dominated (even : Bool) (ℓ e : ℕ) :
    ClockTime.GeneralScale.Dominated (r.table.general even ℓ e)
      (M p.L+8) (M p.L) (p.L+2) z.A := by
  intro x hs hu
  let σ := s (z.limit e) x
  change 0 < σ at hs
  change σ^(p.L+2) * (σ^(M p.L+8) * r.L e x * X x -
    σ^(M p.L+8+M p.L) * r.D e x * (X x^2+σ)) ≤
    r.D e x * σ^(p.L+2) * (σ^(M p.L+8) * z.A * X x -
    σ^(M p.L+8+M p.L) * (X x^2+σ))
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (r.radial_le hs hu) (pow_nonneg hs.le (M p.L+8)))
      (X_nonneg x))
    (pow_nonneg hs.le (p.L+2))
  linarith only [h]

end Stability.Isolation.Compiler.Rows
