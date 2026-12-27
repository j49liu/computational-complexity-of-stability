import Stability.Section09.Extended
import Stability.Section09.SLL.HGAS.Dynamics.PositiveMeanTimeReparametrization
import Stability.Section09.SLL.HGAS.Dynamics.PositiveIntegralClockUniformLower

/-! # Transferring averages and moment bounds to affine time -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS
def Avg (f : ℝ → ℝ) (m : ℝ) :=
  Tendsto (fun T : ℝ => T⁻¹ * integralClock f T) atTop (𝓝 m)

variable {w : ℝ → ℝ} {c : ℝ}

theorem Avg.unbounded (h : Avg w c) (hc : 0 < c) : Tendsto (integralClock w) atTop atTop := by
  have hh := Tendsto.atTop_mul_pos hc (tendsto_id (α := ℝ) (x := atTop)) h
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact mul_inv_cancel_left₀ hT.ne' _

theorem Avg.clock (hw : Continuous w) (hp : ∀ t, 0 < w t)
    (h : Avg w c) (h' : Avg (fun t => w (-t)) c) (hc : 0 < c) : PositiveIntegralClock w := by
  refine ⟨hw,hp,h.unbounded hc,?_⟩
  have he := tendsto_neg_atTop_atBot.comp ((h'.unbounded hc).comp tendsto_neg_atBot_atTop)
  simpa only [Function.comp_def,integralClock_reflect,neg_neg] using he

variable (hw : PositiveIntegralClock w)

theorem average_transfer (h : Avg w c) (hc : 0 < c) {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℝ} (hk : 0 < k) (hz : Avg (fun t => k * w t * f t) 0) :
    Select.MeanZero (fun t => f (hw.orderIso.symm t)) := by
  have h' : Avg (fun t => f t * w t) 0 := by
    have hm := (show Tendsto _ _ _ from hz).div_const k
    rw [zero_div] at hm
    refine hm.congr fun T => ?_
    unfold integralClock
    simp_rw [mul_assoc k,intervalIntegral.integral_const_mul]
    simp_rw [mul_comm (f _)]
    field_simp
  have hv := (show Tendsto _ _ _ from h').div h hc.ne'
  rw [zero_div] at hv
  refine (hv.comp hw.orderIso.symm.tendsto_atTop).congr' ?_
  filter_upwards [hw.orderIso.symm.tendsto_atTop.eventually
    (eventually_gt_atTop (0:ℝ))] with T hT
  have he := inverseClockAverage_eq_ratio hw hf (T := hw.orderIso.symm T) hT.ne'
  have hcT : integralClock w (hw.orderIso.symm T) = T := hw.orderIso.apply_symm_apply T
  rw [hcT] at he
  simp only [Function.comp_apply,Pi.div_apply,hcT]
  exact he.symm

theorem moment_transfer [Fintype ι] {x : ℝ → Vec ι} {m : ℕ}
    (hx : Continuous x) (h : Avg w c) (hc : 0 < c)
    (hb : ∀ t, size (x t)^m * w t ≤ 1) :
    Moment (fun t => x (hw.orderIso.symm t)) m := by
  refine ⟨1/(c/2),?_⟩
  have ht := hw.orderIso.symm.tendsto_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (0:ℝ)),
    ht.eventually ((show Tendsto _ _ _ from h).eventually (lt_mem_nhds (half_lt_self hc)))]
    with T hT hpos
  let t := hw.orderIso.symm T
  have ht₀ : 0 < t := hT
  have hd : c/2 < t⁻¹ * integralClock w t := hpos
  let f := fun s => size (x s)^m
  have hf : Continuous f := (size_continuous.comp hx).pow _
  have he := inverseClockAverage_eq_ratio hw hf ht₀.ne'
  have hcT : integralClock w t = T := hw.orderIso.apply_symm_apply T
  rw [hcT] at he
  rw [hcT] at hd
  apply he.le.trans
  refine div_le_div₀ zero_le_one ?_ (by positivity) hd.le
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht₀.le
    ((hf.mul hw.continuous).intervalIntegrable _ _) intervalIntegrable_const (fun s _ => hb s)
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at hi
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ t⁻¹)).trans_eq (inv_mul_cancel₀ ht₀.ne')

end Stability.Reward
