import Stability.Section09.TypicalFlow
import Stability.Section09.SLL.HGAS.Dynamics.UniformNegativeBlocks

/-! # A block estimate that holds only after a transient -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology
variable {ι κ μ : Type}

open HGAS HGAS.Dynamics MeasureTheory
open scoped BoundedContinuousFunction

variable {X : Type} [MetricSpace X] [CompactSpace X] (ϕ : Flow ℝ X) (x : X)

omit [CompactSpace X] in
theorem transient_bound (f : X →ᵇ ℝ) {T : ℝ} (hT : 0 < T)
    (hh : ∀ᶠ t in atTop, orbitIntegral ϕ f T (ϕ t x) < 0) :
    ∃ C : ℝ, ∀ᶠ t in atTop, orbitIntegral ϕ f t x ≤ C := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hh.and (eventually_ge_atTop 0))
  have ha' : 0 ≤ a := (ha a le_rfl).2
  have h (n : ℕ) : orbitIntegral ϕ f (a+n*T) x ≤ orbitIntegral ϕ f a x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,orbitIntegral_add _ _ (a+n*T)]
      exact (add_le_of_nonpos_right (ha _ (le_add_of_nonneg_right (by positivity))).1.le).trans ih
  refine ⟨orbitIntegral ϕ f a x + ‖f‖*T,?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  let n := ⌊(t-a)/T⌋₊
  have h₀ : (n:ℝ) * T ≤ t-a :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht) hT.le))
  have h₁ : t-a < (n+1:ℝ)*T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)
  let b := a+n*T
  have hb : 0 ≤ t-b := by unfold b; linarith
  have ht' : t-b ≤ T := by unfold b; linarith
  have hi := orbitIntegral_add ϕ f b (t-b) x
  rw [add_sub_cancel] at hi
  rw [hi]
  refine add_le_add (h n) ((le_abs_self _).trans ?_)
  rw [← Real.norm_eq_abs]
  exact (norm_orbitIntegral_le ϕ f _ _).trans
    (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hb]; exact ht') (norm_nonneg _))

theorem block_limsup {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (hb : ∀ d : ℝ, c < d → ∃ T : ℝ, 0 < T ∧
      ∀ᶠ t in atTop, orbitIntegral ϕ (obs (hf.sub (continuous_const (y := d)))) T (ϕ t x) < 0) :
    limsup (fun t => orbitIntegral ϕ (obs hf) t x / t) atTop ≤ c := by
  have hl : ∀ᶠ t : ℝ in atTop, -‖obs hf‖ ≤ orbitIntegral ϕ (obs hf) t x / t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ ht,neg_mul]
    have hi := norm_orbitIntegral_le ϕ (obs hf) t x
    rw [Real.norm_eq_abs,abs_of_pos ht] at hi
    exact (abs_le.mp hi).1
  refine le_of_forall_gt fun d hd => ?_
  obtain ⟨k,hk,hk'⟩ := exists_between hd
  obtain ⟨d',hk',hd'⟩ := exists_between hk'
  apply lt_of_le_of_lt _ hd'
  obtain ⟨S,hS,hb⟩ := hb k hk
  obtain ⟨B,hB⟩ := transient_bound ϕ x _ hS hb
  refine limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ hl) ?_
  have he : Tendsto (fun t : ℝ => B/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0:ℝ),hB,he.eventually
    (gt_mem_nhds (sub_pos.mpr hk'))] with t ht h ht'
  have hv : Continuous (fun s => f (ϕ s x)) := hf.comp (ϕ.continuous continuous_id (continuous_const (y := x)))
  change (∫ s in (0:ℝ)..t, (f (ϕ s x) - k)) ≤ B at h
  rw [intervalIntegral.integral_sub (hv.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  change (∫ s in (0:ℝ)..t, f (ϕ s x)) / t ≤ d'
  rw [div_le_iff₀ ht]
  linarith [(div_lt_iff₀ ht).mp ht']

end Stability.Reward
