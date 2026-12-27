import Stability.Section09.AngularFlow

/-! # Preservation of the label without division by a block norm -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

theorem transport {z : Node → ℝ → ℝ} {v : Point N H} (hv : size v = 5) {t : ℝ}
    (hd : ∀ i, HasDerivAt (z i) (2 * growth i v * z i t) t) :
    HasDerivAt (fun r => ∏ i, z i r) (10 * excess v * ∏ i, z i t) t := by
  apply (HasDerivAt.fun_finsetProd (u := Finset.univ) (fun i _ => hd i)).congr_deriv
  have he : 10 * excess v = ∑ i, 2 * growth i v := by
    rw [← Finset.mul_sum,growth_total hv]
    ring
  rw [he,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul_eq_mul,mul_left_comm,Finset.prod_erase_mul _ (fun i => z i t) hi]

def ratio (v : Point N H) := tagged v / weight v

theorem ratio_nonneg (v : Point N H) : 0 ≤ ratio v :=
  div_nonneg (tagged_nonneg _) (weight_nonneg _)

theorem ratio_eq (v : Point N H) : tagged v = weight v * ratio v := by
  rcases (weight_nonneg v).eq_or_lt with h | h
  · rw [← h,zero_mul]
    exact (tagged_le _).trans_eq h.symm |>.antisymm (tagged_nonneg _)
  exact (mul_div_cancel₀ _ h.ne').symm

namespace Rotor.Path
variable {A : Rotor N H} {e : ℕ} {v : ℝ → Point N H} (h : A.Path e v)
include h

theorem weight_deriv (t : ℝ) :
    HasDerivAt (weight ∘ v) (10 * excess (v t) * weight (v t)) t :=
  transport (z := fun i s => mass i (v s)) (h.unit t) (h.sizes t)

theorem tagged_deriv (t : ℝ) :
    HasDerivAt (tagged ∘ v) (10 * excess (v t) * tagged (v t)) t :=
  transport (z := fun i s => pick i (v s)) (h.unit t) (h.picks t)

theorem rate_cont : Continuous (fun t => 10 * excess (v t)) :=
  continuous_const.mul (excess_form.contDiff.continuous.comp h.cont)

theorem aligned (t : ℝ) : tagged (v t) = weight (v t) * ratio (v 0) := by
  have hj := scalar_linear h.rate_cont h.tagged_deriv t 0
  have hw := scalar_linear h.rate_cont h.weight_deriv t 0
  simp only [Function.comp_apply] at hj hw
  rw [hj,hw,ratio_eq (v 0)]
  ring

theorem zero (hz : weight (v 0) = 0) (t : ℝ) : weight (v t) = 0 := by
  have hw := scalar_linear h.rate_cont h.weight_deriv t 0
  simpa only [Function.comp_apply,hz,zero_mul] using hw

theorem increasing : Monotone (weight ∘ v) :=
  monotone_of_hasDerivAt_nonneg h.weight_deriv
    fun t => mul_nonneg (mul_nonneg (by norm_num) (excess_nonneg (h.unit t))) (weight_nonneg _)

theorem balance (hw : 0 < weight (v 0)) (hc : ∀ t, weight (v t) = weight (v 0)) :
    ∀ t, Balanced (v t) := by
  intro t
  have hd := h.weight_deriv t
  rw [show weight ∘ v = fun _ => weight (v 0) from funext hc] at hd
  have hz := hd.unique (hasDerivAt_const t _)
  rw [hc t] at hz
  exact balanced_of_zero (h.unit t)
    ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hw.ne')).resolve_left (by norm_num))

end Rotor.Path

end Angular
end Stability.Reward

