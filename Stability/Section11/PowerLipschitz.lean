import Stability.Section11.PowerTransfer

/-! Flat perturbations remain flat under analytic maps. -/
noncomputable section
namespace Stability.PowerBound
open Filter Set Topology


variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {x y : ℕ → E} {r : Rate}

omit [NormedSpace ℝ E] in
theorem Flat.near (h : Flat r (fun i => y i - x i)) (hx : Tendsto x along (𝓝 0)) :
    Tendsto y along (𝓝 0) := by
  simpa using h.small.add hx

theorem Flat.image {f : E → G} (h : Flat r (fun i => y i - x i))
    (hx : Tendsto x along (𝓝 0)) (hf : AnalyticAt ℝ f 0) :
    Flat r (fun i => f (y i) - f (x i)) := by
  obtain ⟨K,t,ht,hL⟩ := hf.contDiffAt.exists_lipschitzOnWith
  apply h.bound (C := K) K.coe_nonneg
  filter_upwards [hx.eventually ht,(h.near hx).eventually ht] with i hi hj
  simpa only [dist_eq_norm_sub] using hL.dist_le_mul _ hj _ hi

theorem Flat.transport {f : E → G} (h : Flat r (fun i => y i - x i))
    (hx : Tendsto x along (𝓝 0)) (hf : AnalyticAt ℝ f 0)
    (he : Flat r (fun i => f (x i))) : Flat r (fun i => f (y i)) := by
  simpa using (h.image hx hf).add he

omit [NormedSpace ℝ E] [NormedSpace ℝ G] [CompleteSpace G] in
theorem Flat.pair {z : ℕ → G} (h : Flat r x) (hz : Flat r z) :
    Flat r (fun i => (x i,z i)) := by
  intro k
  filter_upwards [h k,hz k] with i hi hj
  exact max_lt hi hj

/-- A flat residual of any real analytic germ has an exact zero a flat distance away. -/
def Repair (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∀ (f : E → ℝ), AnalyticAt ℝ f 0 → ∀ (r : Rate) (x : ℕ → E),
    Tendsto x along (𝓝 0) → Flat r (fun i => f (x i)) →
    ∃ y : ℕ → E, Flat r (fun i => y i - x i) ∧ ∀ᶠ i in along, f (y i) = 0


end Stability.PowerBound
