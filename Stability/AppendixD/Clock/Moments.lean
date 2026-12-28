import Stability.AppendixD.Clock.Intervals

/-! # The equal arc moment identities for the explicit grid

At a pole the reciprocal chart extends continuously by zero. Strict
increase and the zero at the other endpoint determine the side from
which it approaches zero. -/

noncomputable section
namespace Stability.Isolation.Clock
open Real Set Filter Topology Offsets

namespace Branch
variable {N a b : ℝ} {W p f : ℝ → ℝ} (h : Branch N W p f a b)
include h

theorem from_zero (k : ℝ) (hl : Tendsto f (𝓝 a) (𝓝 0))
    (hr : Tendsto (fun x => (f x)⁻¹) (𝓝 b) (𝓝 0)) :
    (∫ t in a..b, sample W p k t) = coeff N k := by
  have hl' := hl.mono_left (nhdsWithin_le_nhds (s := Ioi a))
  apply h.positive k hl'
  have h₁ : Tendsto (fun x => (f x)⁻¹) (𝓝[<] b) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hr.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsLT h.lt] with x hx
    obtain ⟨y,hay,hyx⟩ := exists_between hx.1
    have hy : y ∈ Ioo a b := ⟨hay,hyx.trans hx.2⟩
    have h₀ : 0 ≤ f y := by
      apply le_of_tendsto hl'
      filter_upwards [Ioo_mem_nhdsGT hay] with z hz
      exact (h.increasing ⟨hz.1,hz.2.trans hy.2⟩ hy hz.2).le
    exact inv_pos.mpr (h₀.trans_lt (h.increasing hy hx hyx))
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp h₁

theorem to_zero (k : ℝ) (hl : Tendsto (fun x => (f x)⁻¹) (𝓝 a) (𝓝 0))
    (hr : Tendsto f (𝓝 b) (𝓝 0)) :
    (∫ t in a..b, sample W p k t) = coeffNeg N k := by
  have hr' := hr.mono_left (nhdsWithin_le_nhds (s := Iio b))
  refine h.negative k ?_ hr'
  have h₁ : Tendsto (fun x => (f x)⁻¹) (𝓝[>] a) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hl.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT h.lt] with x hx
    obtain ⟨y,hxy,hyb⟩ := exists_between hx.2
    have hy : y ∈ Ioo a b := ⟨hx.1.trans hxy,hyb⟩
    have h₀ : f y ≤ 0 := by
      apply ge_of_tendsto hr'
      filter_upwards [Ioo_mem_nhdsLT hyb] with z hz
      exact (h.increasing hy ⟨hy.1.trans hz.1,hz.2⟩ hz.1).le
    exact inv_lt_zero.mpr ((h.increasing hx hy hxy).trans_le h₀)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsLT_zero.comp h₁

end Branch

namespace Grid
variable {m : ℕ} {N : ℝ}

theorem at_zero_limit (i : Fin m) :
    Tendsto (chart (α (m := m)) β) (𝓝 (cut (i,true))) (𝓝 0) := by
  have hz : factor (β i) (cut (i,true)) = 0 := factor_at _
  have hp := bundle_ne (a := α) (fun j => distinct (disjoint j i).symm hz)
  have h := (bundle_cont (β (m := m)) .univ).continuousAt.div
    (bundle_cont (α (m := m)) .univ).continuousAt hp
  simpa only [Pi.div_apply,bundle_zero hz,zero_div] using! h.tendsto

theorem at_pole_limit {t : ℝ} (i : Fin m) (ht : factor (α i) t = 0) :
    Tendsto (fun x => (chart (α (m := m)) β x)⁻¹) (𝓝 t) (𝓝 0) := by
  have hp := bundle_ne (a := β) (fun j => distinct (disjoint i j) ht)
  have h := (bundle_cont (α (m := m)) .univ).continuousAt.div
    (bundle_cont (β (m := m)) .univ).continuousAt hp
  simp only [chart,inv_div]
  simpa only [Pi.div_apply,bundle_zero ht,zero_div] using! h.tendsto

theorem phase_period (m : ℕ) : Function.Periodic (basePhase m) (2*π) := by
  intro x
  unfold basePhase
  have h (u : ℝ) : cotHalf (x+2*π-u) = cotHalf (x-u) := by
    simp [cotHalf,show (x+2*π-u)/2 = (x-u)/2+π by ring]
  simp only [h]

theorem phase_measurable (m : ℕ) : Measurable (basePhase m) := by
  unfold basePhase cotHalf
  fun_prop

variable [NeZero m]

theorem positive_moment (hN : 0 < N) (k : ℝ) (i : Fin m) :
    positiveArc cut (sample (weight m N) (basePhase m) k) i = coeff N k := by
  have hper : Function.Periodic (sample (weight m N) (basePhase m) k) (2*π) :=
    fun t => by rw [sample,sample,weight_periodic _ _ _,phase_period _ _]
  rw [positive_unwrap hper (fun a b => sample_integrable
    ((weight_continuous m hN).intervalIntegrable a b) (phase_measurable m) k)]
  apply (branch N (pos_lt i) (fun _ ht => regular_pos i ht)).from_zero k (at_zero_limit _)
  apply at_pole_limit i
  rw [poleEnd,at_pole]
  split
  · rw [factor_shift,factor_at,neg_zero]
  exact factor_at _

theorem negative_moment (_hN : 0 < N) (k : ℝ) (i : Fin m) :
    negativeArc cut (sample (weight m N) (basePhase m) k) i = coeffNeg N k :=
  (branch N (Grid.order.pair i) (fun _ ht => regular_neg i ht)).to_zero k
    (at_pole_limit i (factor_at _)) (at_zero_limit i)

end Grid
end Stability.Isolation.Clock
