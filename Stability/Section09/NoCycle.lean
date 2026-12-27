import Stability.Section09.Copies
import Stability.Section09.PeriodicTests

/-! # A positive angular period cannot return the squared radius -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open Tests.Data Rates.Universal
namespace Angular
variable {N H : ℕ}

namespace Rotor.Path
variable {A : Rotor N H} {e : ℕ} {v : ℝ → Point N H} (h : A.Path e v)
include h

theorem no_cycle {T : ℝ} (ht : 0 < T) (hv : Function.Periodic v T) {s : ℝ → ℝ} {C : ℝ}
    (hs : Track (ratio (v 0)) C (weight ∘ v) (A.observe ∘ v) s) :
    s T ≠ s 0 := by
  intro he
  have hw : 0 < weight (v 0) := (weight_nonneg _).lt_of_ne (fun hz =>
    (hs.no_return (.inr (fun t _ => h.zero hz.symm t)) ht).ne he)
  have hq : 0 < ratio (v 0) := hs.label.lt_of_ne (fun hz =>
    (hs.no_return (.inl hz.symm) ht).ne he)
  have hb := h.balance hw (((periodic_returns hv ht).map
    weight_form.contDiff.continuous).constant h.increasing)
  have hp := h.project hb
  have hq' : 0 < label ((chart ∘ v) 0) := by
    rw [ratio,(hb 0).one,div_one,(hb 0).reads] at hq
    exact hq
  have hl (t : ℝ) : (A.observe ∘ v) t ≤ -1 := by
    rw [Function.comp_apply,A.observe_eq (hb t)]
    exact hp.low_all (hv.comp chart) ht hq' t
  have hr := hs.return_mean ht he (fun t _ => (hb t).one)
  have hc := A.observe_form.contDiff.continuous.comp h.cont
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht.le
    (hc.intervalIntegrable _ _) intervalIntegrable_const (fun t _ => hl t)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  rw [total,le_div_iff₀ ht] at hr
  linarith

end Rotor.Path

end Angular
end Stability.Reward

