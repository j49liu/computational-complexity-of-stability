import Stability.AppendixD.Compiler.GeneralErrors
import Stability.AppendixD.Physical.Ratios
import Stability.AppendixD.GeneralPhysical

/-! # The general polynomial field meets the physical estimates -/
noncomputable section
namespace Stability.Isolation.Compiler.Rows
open Plane LocalFlow Physical Offsets ClockTime.GeneralScale Stability.Isolation.Geometry Filter Topology

variable {G : Test} {p : Plan (fun _ _ => 1) (fun e σ => G e σ⁻¹)}
  {z : p.Choice} (d : Rows z) {even : Bool} {ℓ e : ℕ}

theorem general_input (hf : LocallyLipschitz (d.table.general even ℓ e).field) :
    GeneralInput z e (d.table.general even ℓ e) := by
  let m := d.table.general even ℓ e
  refine ⟨d.valid.general_data_lip hf,rfl,d.dominated even ℓ e,fun A hA => ?_⟩
  filter_upwards [tendsto_inv_atTop_nhdsGT_zero.eventually (d.small_terms e hA)] with w hw
  intro x r t ht hl ha
  let y := run m.field x t
  have hs : s (z.limit e) y = w⁻¹ := r.parameter_at ht hl
  obtain ⟨hv,hr,hc⟩ := hw y hs ha
  obtain ⟨hφ,hy,hd⟩ := Track.general_ratios d r ht hl
  have hp : 0 < w⁻¹ := r.pos
  have hk : 0 < (w⁻¹)^(p.L+2) := pow_pos hp _
  let v := (w⁻¹)^m.q / m.D y
  have hv' : 0 ≤ v := hv
  have hn : 0 ≤ noise (M p.L) w⁻¹ := by unfold noise damping; positivity
  refine ⟨hφ.trans_le ?_,-(v / (w⁻¹)^(p.L+2)),?_,hy.trans ?_⟩
  · change |m.correction y / m.D y| ≤ _
    have hσ : s m.c y = w⁻¹ := hs
    rw [Model.correction,hσ]
    split
    · rw [show X y ^ 2 * (w⁻¹)^m.q * y.1 0 / m.D y = X y ^ 2 * v * y.1 0 by
        unfold v
        ring]
      exact hc
    simpa only [zero_div,abs_zero] using hn
  · rw [abs_neg,abs_of_nonneg (div_nonneg hv' hk.le),div_le_iff₀' hk]
    exact hr
  rw [mul_add ((w⁻¹)^(p.L+2)),mul_neg,mul_div_cancel₀ _ hk.ne',← sub_eq_add_neg]

end Stability.Isolation.Compiler.Rows
