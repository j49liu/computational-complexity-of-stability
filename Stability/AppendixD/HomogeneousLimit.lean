import Stability.AppendixD.HomogeneousTurns
import Stability.AppendixD.Geometry.Dynamics
import Stability.AppendixD.Arithmetic.Interface

/-! # Homogeneous passage estimates in physical time

Only upper bounds on partial turns are required. The estimates give
attraction for each interior orbit even when the amplification over
the family of such orbits is unbounded.
-/

noncomputable section
namespace Stability.Isolation.Passage
open Plane Real Set Filter Topology Stability.Isolation.Geometry

structure Trace (γ : ℝ → State) (H δ : ℝ) : Prop where
  pos : 0 < H
  radius : ∀ t, 0 ≤ t → 0 < X (γ t)
  sections : ∃ (p y : ℕ → ℝ) (h : ℝ) (k : ℝ → ℕ),
    (∀ i, HomTurn h H (p i) (p (i+1)) (y i) (y (i+1))) ∧
    Tendsto k atTop atTop ∧ y 0 ≤ log (X (γ 0)) + δ ∧
    ∀ t, 0 ≤ t → log (X (γ t)) ≤ y (k t) + δ

variable {H δ : ℝ} {γ : ℝ → State}

theorem Trace.gain (tr : Trace γ H δ) {m : ℝ} (hm : 0 < m) (hh : m ≤ H)
    {t : ℝ} (ht : 0 ≤ t) :
    X (γ t) ≤ exp (2*δ + 1024/m) * X (γ 0) := by
  obtain ⟨p,y,h,k,hT,_,h₀,h₁⟩ := tr.sections
  have h₂ := hom_segment (h := h) (p := p) (y := y) (m := k t) tr.pos (fun i _ => hT i)
  have hs := (hT 0).scale
  have hn : 0 ≤ (k t : ℝ)*(h/4) := by positivity
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1024) hm hh
  rw [← log_le_log_iff (tr.radius t ht) (mul_pos (exp_pos _) (tr.radius 0 le_rfl)),
    log_mul (exp_pos _).ne' (tr.radius _ le_rfl).ne',log_exp]
  linarith [h₁ t ht]

theorem Trace.limit (tr : Trace γ H δ) : Tendsto γ atTop (𝓝 0) := by
  obtain ⟨p,y,h,k,hT,hk,_,h₁⟩ := tr.sections
  have hd := (hom_decay hT).comp hk
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop 0,hd.eventually (eventually_lt_atBot (log (ε^2) - δ))]
    with t ht hyt
  have he : y (k t) < log (ε^2) - δ := hyt
  have hx := (log_lt_log_iff (tr.radius t ht) (by positivity : 0 < ε^2)).mp
    (by linarith [h₁ t ht])
  rw [dist_zero_right]
  nlinarith [norm_sq (γ t)]

/-- The scalar test determines a lower bound for H uniform in the
interior direction when the indexed set is finite. -/
def factor (B : ℝ → ℝ) (z : ℝ) := z + B (z⁻¹)

theorem floor_bound {B : ℝ → ℝ} (hn : ∀ t, 0 < t → 0 ≤ B t)
    (hf : ∀ᶠ t in atTop, 1 ≤ B t) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ℝ, 0 < z → m ≤ factor B z := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hf
  let W := max 1 T
  have hw : 0 < W := by unfold W; positivity
  refine ⟨min 1 W⁻¹,by positivity,fun z hz => ?_⟩
  unfold factor
  rcases le_total W (z⁻¹) with h|h
  · exact min_le_of_left_le (by linarith [hT _ ((le_max_right _ _).trans h)])
  exact min_le_of_right_le ((inv_le_comm₀ hw hz |>.mpr h).trans
    (le_add_of_nonneg_right (hn _ (inv_pos.mpr hz))))

end Stability.Isolation.Passage
