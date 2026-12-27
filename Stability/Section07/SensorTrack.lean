import Stability.Section07.SensorCrossing

/-! A pointwise neighborhood of a middle crossing suffices. Its
constants can depend on the limiting point but not the scale of
the selected trajectory approaching it. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

namespace Sensor
open Metric
variable {G : U → U} {D Y : U → ℝ} {K A : Set U} {δ q : ℝ} {v : ℝ → U}

structure Middle (G : U → U) (Y : U → ℝ) (K A : Set U) : Prop where
  plane : ∀ x ∈ A, Y x = 0
  up : ∀ x ∈ K, x ∈ A → 0 < slope G Y x
  extend : ∀ x ∈ K, x ∈ A → ∀ᶠ u in 𝓝 x, u ∈ K → Y u = 0 → u ∈ A

def TrueAt (A : Set U) (D : U → ℝ) (v : ℝ → U) (q δ : ℝ) :=
  ∀ s, v s ∈ A → |D (v s)/q - 1| < δ/40

theorem Middle.near (h : Middle G Y K A) (hk : IsCompact K) (hg : Continuous G)
    (hd : ContDiff ℝ 1 D) (hy : ContDiff ℝ 1 Y)
    {x : U} (hx : x ∈ K) (ha : x ∈ A) (δ : ℝ) :
    ∃ M : ℝ, ∀ᶠ u in 𝓝 x, ∀ (v : ℝ → U) (t q : ℝ), v t = u →
      Path G K v → 0 < q → TrueAt A D v q δ →
      |D u - q| ≤ δ/40 * q + M*|Y u| := by
  obtain ⟨L,hL,hbound⟩ := path_bound hk hg hd
  obtain ⟨c,hc,hc'⟩ := exists_between (h.up _ hx ha)
  have hlo : ∀ᶠ u in 𝓝 x, c < slope G Y u :=
    (slope_cont hg hy).continuousAt.eventually (lt_mem_nhds hc')
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp (hlo.and (h.extend _ hx ha))
  have hcont : Continuous (fun u => L * (|Y u|/c) + dist u x) :=
    (continuous_const.mul (hy.continuous.abs.div_const _)).add (continuous_id.dist continuous_const)
  have h₀ : L * (|Y x|/c) + dist x x < ε := by simpa [h.plane x ha] using hε
  refine ⟨L/c,?_⟩
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h₀)] with u hu
  intro v t q he hv hq hread
  subst u
  have hloc (s : ℝ) (hs : |s-t| ≤ |Y (v t)|/c) : v s ∈ ball x ε := by
    apply mem_ball.mpr
    exact (dist_triangle _ (v t) _).trans_lt ((add_le_add_left
      ((hbound v hv s t).1.trans (mul_le_mul_of_nonneg_left hs hL.le)) _).trans_lt hu)
  obtain ⟨s,hs,hs'⟩ := zero_near hc (hv.speed hy) (t := t)
    (fun s hs => (hε' (hloc s hs)).1.le)
  have hm := hread s ((hε' (hloc s hs)).2 (hv.live s) hs')
  rw [div_sub_one hq.ne',abs_div,abs_of_pos hq,div_lt_iff₀ hq] at hm
  have hterm : |D (v t) - D (v s)| ≤ L/c * |Y (v t)| := by
    rw [abs_sub_comm,div_mul_eq_mul_div,mul_div_assoc]
    exact (hbound v hv s t).2.trans (mul_le_mul_of_nonneg_left hs hL.le)
  exact (abs_sub_le _ (D (v s)) _).trans (by linarith)

end Sensor
end Stability.Radial.Lift
