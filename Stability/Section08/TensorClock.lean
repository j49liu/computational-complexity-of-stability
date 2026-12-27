import Stability.Section08.TensorSphere

/-! # Time change and accumulated reward over any signed interval -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

open intervalIntegral MeasureTheory

theorem clock_onto {c : ℝ → ℝ} (hc : Continuous c)
    {b : ℝ} (hb : 0 < b) (hl : ∀ t, b ≤ c t) : Function.Surjective (clock c) := by
  have hcont : Continuous (clock c) :=
    continuous_iff_continuousAt.mpr fun t => (clock_deriv hc t).continuousAt
  intro s
  rcases le_total 0 s with hs|hs
  · have ht := div_nonneg hs hb.le
    have h := integral_mono_on (μ := volume) (f := fun _ => b) ht
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun u _ => hl u)
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,div_mul_cancel₀ _ hb.ne'] at h
    obtain ⟨u,_,hu⟩ := intermediate_value_Icc ht hcont.continuousOn
      (show s ∈ Icc (clock c 0) (clock c (s/b)) from ⟨by simpa using hs, h⟩)
    exact ⟨u,hu⟩
  have ht := div_nonpos_of_nonpos_of_nonneg hs hb.le
  have h := integral_mono_on (μ := volume) (f := fun _ => b) ht
    intervalIntegrable_const (hc.intervalIntegrable _ _) (fun u _ => hl u)
  rw [intervalIntegral.integral_const,zero_sub,smul_eq_mul,neg_mul,div_mul_cancel₀ _ hb.ne',
    integral_symm,neg_le_neg_iff] at h
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc ht hcont.continuousOn
    (show s ∈ Icc (clock c (s/b)) (clock c 0) from ⟨h, by simpa using hs⟩)
  exact ⟨u,hu⟩

theorem clock_integral {c r g : ℝ → ℝ} (hc : Continuous c) (hr : Continuous r)
    (hg : Continuous g) (he : ∀ t, r (clock c t) * c t = g t) (a b : ℝ) :
    (∫ s in clock c a..clock c b, r s) = ∫ t in a..b, g t := by
  have hd (t : ℝ) : HasDerivAt (clock r ∘ clock c) (g t) t := by
    rw [← he]
    exact (clock_deriv hr _).comp t (clock_deriv hc t)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => clock_deriv hr t)
      (hr.intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable _ _)]
  rfl

namespace BaseFlow
open Direction
variable {D : ℕ} {P : MvPolynomial (Fin k) ℤ} {q : ℝ → Direction k}

theorem shifted (hp : Path D P q) (a : ℝ) : Path D P (fun t => q (t+a)) :=
  ⟨fun _ => hp.unit _,fun t => (hp.flow _).comp_add_const t a⟩

theorem intervals {j : Fin k} {L : ℝ}
    (h : ∀ q, Path D P q → ∀ t, 0 ≤ t → growth D j q t ≤ L)
    (hp : Path D P q) {a b : ℝ} (hab : a ≤ b) : (∫ t in a..b, rate D j (q t)) ≤ L := by
  have h' := h _ (shifted hp a) (b-a) (sub_nonneg.mpr hab)
  rw [growth,integral_comp_add_right (fun t => rate D j (q t)) a,
    zero_add,sub_add_cancel] at h'
  exact h'

end BaseFlow

end Stability.Uniform.Tensor
