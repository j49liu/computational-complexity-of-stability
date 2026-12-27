import Stability.Section09.TimeMean
import Stability.Section09.CapReward
import Stability.Section09.SLL.HGAS.Clocks.RecurrentControllerFlow

/-! # Recurrent primitives and nonnegative derivatives -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS

structure Returns {X : Type} [TopologicalSpace X] (x : ℝ → X) : Prop where
  forward : ForwardRecurrentAt x 0
  backward : ForwardRecurrentAt (fun t => x (-t)) 0

theorem Returns.map_at {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : ℝ → X} (hr : Returns x) {f : X → Y} (hf : ContinuousAt f (x 0)) :
    Returns (f ∘ x) :=
  ⟨hr.forward.map_continuousAt hf,
   hr.backward.map_continuousAt (f := f) (by simpa using hf)⟩

theorem Returns.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : ℝ → X} (hr : Returns x) {f : X → Y} (hf : Continuous f) :
    Returns (f ∘ x) := hr.map_at hf.continuousAt

theorem Returns.constant {x : ℝ → ℝ} (hr : Returns x)
    (h : Monotone x) (t : ℝ) : x t = x 0 := by
  obtain ⟨s,hs,hs'⟩ := hr.forward
  obtain ⟨r,hr,hr'⟩ := hr.backward
  simp only [neg_zero] at hr'
  apply le_antisymm
  · exact ge_of_tendsto hs' ((hs.eventually (eventually_ge_atTop t)).mono fun _ hi => h hi)
  · exact le_of_tendsto hr' ((hr.eventually (eventually_ge_atTop (-t))).mono
      fun _ hi => h (neg_le.mp hi))

theorem Returns.vanish {x g : ℝ → ℝ} (hr : Returns x)
    (hd : ∀ t, HasDerivAt x (g t) t) (hp : ∀ t, 0 ≤ g t) (t : ℝ) : g t = 0 := by
  have he := funext (hr.constant (monotone_of_hasDerivAt_nonneg hd hp))
  have hi := hd t
  rw [he] at hi
  exact hi.unique (hasDerivAt_const t _)

theorem zero_mean {x g : ℝ → ℝ} (hr : ForwardRecurrentAt x 0)
    (hd : ∀ t, HasDerivAt x (g t) t) (hc : Continuous g)
    (hm : ∃ m, Avg g m) : Avg g 0 := by
  obtain ⟨m,hm⟩ := hm
  obtain ⟨s,hs,hs'⟩ := hr
  have hl := (tendsto_inv_atTop_zero.comp hs).mul (hs'.sub_const (x 0))
  rw [zero_mul] at hl
  have he (n : ℕ) : integralClock g (s n) = x (s n) - x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)
  have hm' := (show Tendsto _ _ _ from hm).comp hs
  simp only [Function.comp_def,he] at hm'
  rwa [← tendsto_nhds_unique hm' hl]


end Stability.Reward

