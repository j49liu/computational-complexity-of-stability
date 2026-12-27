import Mathlib

/-! # Integrating the radial variation identity -/
noncomputable section
namespace Stability.Period.Branch
open Set Filter Topology MeasureTheory intervalIntegral

variable {R : ℝ}
def SmoothStrip (R : ℝ) (f : ℝ → ℝ → ℝ) :=
  ∀ t r : ℝ, r ∈ Icc 0 R → ContinuousAt (fun x : ℝ × ℝ => f x.1 x.2) (t,r)

theorem SmoothStrip.int {f : ℝ → ℝ → ℝ} (h : SmoothStrip R f)
    (hr : 0 ≤ R) (t : ℝ) : IntervalIntegrable (f t) volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hr]
  intro r h'
  exact ((h t r h').comp (f := fun x => (t,x))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem integrate_time {S dS : ℝ → ℝ → ℝ} (hr : 0 ≤ R)
    (hs : SmoothStrip R S) (hd : SmoothStrip R dS)
    (h : ∀ t r : ℝ, r ∈ Icc 0 R → HasDerivAt (fun u => S u r) (dS t r) t) (t : ℝ) :
    HasDerivAt (fun u => ∫ r in (0:ℝ)..R, S u r) (∫ r in (0:ℝ)..R, dS t r) t := by
  let I := Icc (t-1) (t+1)
  have hb : ContinuousOn (fun z : ℝ × ℝ => dS z.1 z.2) (I ×ˢ Icc 0 R) :=
    fun x hx => (hd x.1 x.2 hx.2).continuousWithinAt
  obtain ⟨K,hk⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hb
  have hi : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := S) (F' := dS)
    (bound := fun _ => K) hi (Eventually.of_forall fun x =>
      (hs.int hr x).def'.aestronglyMeasurable) (hs.int hr t)
      (hd.int hr t).def'.aestronglyMeasurable ?_ intervalIntegrable_const ?_).2
  · filter_upwards with r h' x hx
    rw [uIoc_of_le hr] at h'
    exact hk (x,r) ⟨hx,Ioc_subset_Icc_self h'⟩
  filter_upwards with r h' x _
  rw [uIoc_of_le hr] at h'
  exact h _ _ (Ioc_subset_Icc_self h')

theorem radial_primitive {S dS : ℝ → ℝ → ℝ} {T X Y : ℝ → ℝ} {a b : ℝ}
    (hr : 0 ≤ R) (hs : SmoothStrip R S) (hd : SmoothStrip R dS)
    (h : ∀ t r : ℝ, r ∈ Icc 0 R → HasDerivAt (fun u => S u r) (dS t r) t) (t : ℝ)
    (hx : IntervalIntegrable X volume 0 R) (hy : IntervalIntegrable Y volume 0 R)
    (h₀ : T 0 = 0)
    (hT : ∀ r ∈ Icc 0 R, HasDerivAt T (dS t r - (a*X r+b*Y r)) r) :
    HasDerivAt (fun u => ∫ r in (0:ℝ)..R, S u r)
      (a*(∫ r in (0:ℝ)..R, X r) + b*(∫ r in (0:ℝ)..R, Y r) + T R) t := by
  have hi := hx.const_mul a
  have hj := hy.const_mul b
  have he := integral_eq_sub_of_hasDerivAt (f := T)
    (f' := fun r => dS t r - (a*X r+b*Y r)) (a := 0) (b := R)
    (by rw [uIcc_of_le hr]; exact hT) ((hd.int hr t).sub (hi.add hj))
  rw [integral_sub (hd.int hr t) (hi.add hj),integral_add hi hj,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,h₀,sub_zero] at he
  convert! integrate_time hr hs hd h t using 1
  linarith

end Stability.Period.Branch
