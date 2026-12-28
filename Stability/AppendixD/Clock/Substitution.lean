import Stability.AppendixD.Clock.Turn
import Stability.AppendixD.Clock.Concentration

/-! # Equal integrals on the arcs of a given sign

The change of variables takes place on open intervals. It therefore
needs no endpoint values for the singular phase or its exponential.
The last positive arc is integrated across the cut using periodicity. -/

noncomputable section
namespace Stability.Isolation.Clock
open Set Real Filter Topology MeasureTheory Offsets

structure Branch (N : ℝ) (W p f : ℝ → ℝ) (a b : ℝ) : Prop where
  lt : a < b
  differentiable : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x
  pos : ∀ x ∈ Ioo a b, 0 < deriv f x
  weight : ∀ x ∈ Ioo a b, W x = deriv f x * kernel N (f x)
  phase : ∀ x ∈ Ioo a b, p x = ripple (f x)

namespace Branch
variable {N a b : ℝ} {W p f : ℝ → ℝ} (h : Branch N W p f a b)
include h

theorem continuous : ContinuousOn f (Ioo a b) :=
  fun x hx => (h.differentiable x hx).continuousAt.continuousWithinAt

theorem increasing : StrictMonoOn f (Ioo a b) :=
  strictMonoOn_of_deriv_pos (convex_Ioo _ _) h.continuous
    (fun x hx => h.pos x (interior_subset hx))

theorem substitution (k : ℝ) :
    (∫ t in a..b, sample W p k t) =
      ∫ u in f '' Ioo a b, sample (kernel N) ripple k u := by
  rw [intervalIntegral.integral_of_le h.lt.le,integral_Ioc_eq_integral_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx => (h.differentiable x hx).hasDerivAt.hasDerivWithinAt) h.increasing.injOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp only [sample]
  rw [h.weight _ hx,h.phase _ hx,abs_of_pos (h.pos _ hx),Complex.ofReal_mul,
    Complex.real_smul,mul_assoc]

theorem positive (k : ℝ) (hl : Tendsto f (𝓝[>] a) (𝓝 0))
    (hr : Tendsto f (𝓝[<] b) atTop) :
    (∫ t in a..b, sample W p k t) = coeff N k := by
  have him : f '' Ioo a b = Ioi 0 := by
    refine Subset.antisymm ?_ (isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsGT h.lt)) (le_principal_iff.mpr (Ioo_mem_nhdsLT h.lt))
      h.continuous hl hr)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hay,hyx⟩ := exists_between hx.1
    have hy : y ∈ Ioo a b := ⟨hay,hyx.trans hx.2⟩
    have h₀ : 0 ≤ f y := by
      apply le_of_tendsto hl
      filter_upwards [Ioo_mem_nhdsGT hay] with z hz
      exact (h.increasing ⟨hz.1,hz.2.trans hy.2⟩ hy hz.2).le
    exact h₀.trans_lt (h.increasing hy hx hyx)
  rw [h.substitution,him,coeff]

theorem negative (k : ℝ) (hl : Tendsto f (𝓝[>] a) atBot)
    (hr : Tendsto f (𝓝[<] b) (𝓝 0)) :
    (∫ t in a..b, sample W p k t) = coeffNeg N k := by
  have him : f '' Ioo a b = Iio 0 := by
    refine Subset.antisymm ?_ (isPreconnected_Ioo.intermediate_value_Iio
      (le_principal_iff.mpr (Ioo_mem_nhdsGT h.lt)) (le_principal_iff.mpr (Ioo_mem_nhdsLT h.lt))
      h.continuous hl hr)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hxy,hyb⟩ := exists_between hx.2
    have hy : y ∈ Ioo a b := ⟨hx.1.trans hxy,hyb⟩
    have h₀ : f y ≤ 0 := by
      apply ge_of_tendsto hr
      filter_upwards [Ioo_mem_nhdsLT hyb] with z hz
      exact (h.increasing hy ⟨hy.1.trans hz.1,hz.2⟩ hz.1).le
    exact (h.increasing hx hy hxy).trans_le h₀
  rw [h.substitution,him,coeffNeg]

end Branch

theorem phase_periodic {ι : Type} [Fintype ι] (S : Schedule ι) :
    Function.Periodic S.phase (2*π) := by
  intro x
  unfold Schedule.phase
  have h (u : ℝ) : cotHalf (x+2*π-u) = cotHalf (x-u) := by
    simp [cotHalf,show (x+2*π-u)/2 = (x-u)/2+π by ring]
  simp only [h]

variable {m : ℕ} [NeZero m]

def poleEnd (t : Endpoint m → ℝ) (i : Fin m) :=
  if i = 0 then t (i,false) + 2*π else t (i,false)

theorem positive_unwrap {t : Endpoint m → ℝ} {F : ℝ → ℂ}
    (hf : Function.Periodic F (2*π)) (hi : ∀ a b, IntervalIntegrable F volume a b) (i : Fin m) :
    positiveArc t F i = ∫ x in t (i-1,true)..poleEnd t i, F x := by
  rw [positiveArc,poleEnd]
  split
  · have he := intervalIntegral.integral_comp_add_right (a := 0) (b := t (i,false)) F (2*π)
    simp only [hf _,zero_add] at he
    rw [he,add_comm,intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  rfl

end Stability.Isolation.Clock
