import Stability.AppendixD.GeneralPhysical

/-! # Passage through a bounded radial strip

The harmonic input may grow as a negative power of the parameter.
The radial factor contains two extra powers, so even this largest
possible contribution to the passage bound tends to zero. -/

noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage ClockTime ClockTime.GeneralScale
open Stability.Isolation.Geometry
open Offsets (Plan Test M)

variable {G : Test} {p : Plan (fun _ _ => 1) (fun e σ => G e σ⁻¹)}
  {z : p.Choice} {m : Model} {x : State} {e : ℕ} {w A a b η : ℝ}

namespace Window
variable {r : Track z e w⁻¹ m x} (h : Window r A)
include h

theorem amplitude : (w⁻¹)^(p.L+2) * |G e w| ≤ (w⁻¹)^2*p.c e := by
  have he := (p.harmonic₂ e r.pos h.scale.unit).1
  rw [inv_inv] at he
  rw [pow_add,mul_comm ((w⁻¹)^p.L),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

theorem sections (ha : 0 ≤ a) (hl : Live m.field x b)
    (hx : ∀ t ∈ Icc a b, radius m x t ≤ A)
    (he : 2*drift (M p.L) (p.L+2) A z.A w⁻¹ + 2*(1024*η*((w⁻¹)^2*p.c e)) < log 2) :
    Sections (G e w) η a b (radius m x) := by
  have hp := r.pos
  have hA := zero_lt_one.trans_le h.one
  let θ (t : ℝ) := r.l.θ t / (2*π)
  have hc : ContinuousOn θ (Icc a b) := (r.l.continuous ha hl).div_const _
  have hm : MonotoneOn θ (Icc a b) := by
    intro u hu v hv huv
    exact div_le_div_of_nonneg_right
      ((r.l.strict r.data r.positive r.inside ha hl).monotoneOn hu hv huv) two_pi_pos.le
  have hd : 0 ≤ drift (M p.L) (p.L+2) A z.A w⁻¹ := by
    unfold drift densityBound noise damping
    positivity
  have hv (t) (ht : t ∈ Icc a b) := live_earlier hl (ha.trans ht.1) ht.2
  refine ⟨θ,r.phase,height (M p.L) w⁻¹,(w⁻¹)^(p.L+2),ratio,w⁻¹,
    (w⁻¹)^2*p.c e,_,hc,hm,hd,by positivity,he,h.amplitude,?_,?_⟩
  · intro u hu v hv' huv hθ
    have ht : r.l.θ v ≤ r.l.θ u + 2*π := by
      unfold θ at hθ
      rw [div_le_iff₀ two_pi_pos,add_mul,div_mul_cancel₀ _ two_pi_pos.ne',one_mul] at hθ
      exact hθ
    exact (abs_le.mp (h.estimate (ha.trans hu.1) huv (hv v hv') ht
      (fun t ht => hx t (Icc_subset_Icc hu.1 hv'.2 ht)))).2
  intro u hu v hv' huv _ _ hθ
  have ht : r.l.θ v = r.l.θ u + 2*π := by
    unfold θ at hθ
    rw [div_eq_iff two_pi_pos.ne',add_mul,div_mul_cancel₀ _ two_pi_pos.ne',one_mul] at hθ
    exact hθ
  exact h.turn (ha.trans hu.1) huv (hv v hv') ht
    (fun t ht => hx t (Icc_subset_Icc hu.1 hv'.2 ht))

end Window

namespace GeneralInput
variable (h : GeneralInput z e m)

theorem small_inverse (z : p.Choice) (e : ℕ) :
    ∀ᶠ w : ℝ in atTop, 0 < w⁻¹ ∧ w⁻¹ < z.limit e := by
  have hp : 0 < z.limit e := z.positive e
  exact tendsto_inv_atTop_nhdsGT_zero.eventually (Ioo_mem_nhdsGT hp)

private theorem budget (p : Plan (fun _ _ => 1) (fun e σ => G e σ⁻¹))
    (z : p.Choice) (e : ℕ) (A η : ℝ) :
    ∀ᶠ w : ℝ in atTop,
      2*drift (M p.L) (p.L+2) A z.A w⁻¹ + 2*(1024*η*((w⁻¹)^2*p.c e)) < log 2 := by
  have hz : Tendsto (fun w : ℝ => w⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhdsGT_zero.mono_right nhdsWithin_le_nhds
  have hd := (drift_limit (M p.L) (p.L+2) A z.A).comp tendsto_inv_atTop_nhdsGT_zero
  have ht : Tendsto (fun w : ℝ => 2*drift (M p.L) (p.L+2) A z.A w⁻¹ +
      2*(1024*η*((w⁻¹)^2*p.c e))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hd.const_mul 2).add
      ((((hz.pow 2).mul_const (p.c e : ℝ)).const_mul (1024*η)).const_mul 2)
  exact ht.eventually (gt_mem_nhds (log_pos (by norm_num : (1:ℝ) < 2)))

include h in
theorem radial (hf : LocallyLipschitz m.field) :
    RadialData (evolution_lip hf m.field_zero) (fun u => (s m.c u)⁻¹) (G e) := by
  refine ⟨GeneralScale.compact h.data (zero_lt_one.trans_le z.pos) h.dominated,fun η _ => ?_⟩
  let A := max 1 (2*η)
  filter_upwards [h.windows (show 1 ≤ A from le_max_left _ _),small_inverse z e,budget p z e A η]
    with w hw hz he
  intro u hu a b ha _ hl hx
  have hu' : s m.c u = w⁻¹ := by
    change (s m.c u)⁻¹ = w at hu
    rw [← hu,inv_inv]
  obtain ⟨l⟩ := h.data.angles (x := u) (by rw [hu',h.c]; exact hz.2)
  let r : Track z e w⁻¹ m u := ⟨h.data,h.c,hz.1,hz.2,hu',l⟩
  exact (hw u r).sections ha hl (fun _ ht => (hx ht).2.trans (le_max_right _ _)) he

end GeneralInput
end Stability.Isolation.Physical
