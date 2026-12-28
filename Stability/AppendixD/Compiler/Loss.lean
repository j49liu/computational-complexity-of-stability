import Stability.AppendixD.Compiler.Valid
import Stability.AppendixD.Offsets.FactorBounds

/-!
# Uniform bounds near the cone of equal squared radii

The lower-bound constant depends on the final choice of c. Only the
exponents are uniform in the input. The turn estimates that choose c
use no lower bound on the clock.
-/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Offsets Stability.Isolation.Geometry Filter Topology
variable {f g : Test} {p : Plan f g} {z : p.Choice} (r : Rows z)

theorem lower (e : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : State, 0 < s (z.limit e) x → s (z.limit e) x ≤ z.limit e/2 →
      C * s (z.limit e) x ^ (2*p.K) ≤ r.D e x := by
  obtain ⟨C,hC,h⟩ := Factors.lower_sharp z e
  refine ⟨(1/8)^r.k * C,by positivity,fun x hs hu => ?_⟩
  have hp : 0 < z.limit e := z.positive _
  have hl := hu.trans_lt (half_lt_self hp)
  obtain ⟨hz,hw⟩ := off_axes hl
  obtain ⟨t,u,he⟩ := point_cover x
  change doubledPoint _ _ _ _ = x at he
  have he' := r.d_eq e _ _ t u (Real.sqrt_pos.mpr hz) (Real.sqrt_pos.mpr hw)
  dsimp only at he'
  rw [he] at he'
  rw [he',mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (mask_lower hp hu) _)
    (h _ hs hl.le t u) (by positivity) (pow_nonneg (mask_pos hz hw).le _)

theorem loss (e : ℕ) :
    ∀ᶠ σ : ℝ in 𝓝[>] 0, ∀ x, s (z.limit e) x = σ →
      σ^(q p) / r.D e x ≤ σ^(2*M p.L+8+(p.L+2)+4) := by
  obtain ⟨C,hC,h⟩ := r.lower e
  have hp : 0 < z.limit e := z.positive _
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hp)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hC)] with σ hσ hu hσC
  change 0 < σ at hσ
  change σ < z.limit e / 2 at hu
  change σ < C at hσC
  have h₁ := ((half_lt_self hp).trans (z.lt_one e))
  have h₂ : σ^2 ≤ C := by nlinarith
  intro x hx
  have hh := h x (hx.symm ▸ hσ) (hx.symm ▸ hu.le)
  rw [hx] at hh
  have hd : 0 < r.D e x := (by positivity : 0 < C*σ^(2*p.K)).trans_le hh
  rw [div_le_iff₀ hd]
  change σ ^ (power p + target p + 2) ≤ σ ^ target p * _
  rw [pow_add,pow_add,mul_comm (σ^power p),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by rw [mul_comm]; exact (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans hh)
    (by positivity)

end Stability.Isolation.Compiler.Rows
