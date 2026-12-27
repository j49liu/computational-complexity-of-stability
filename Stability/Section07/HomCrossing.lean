import Stability.Section07.HomCollar

/-! Both endpoints are on a closed disk disjoint from the inspection
section. Hence a nearby zero of the transverse coordinate belongs to
the very same finite arc. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Filter Topology Metric
open Radial.Lift.Sensor
variable {G : U → U} {D Y : U → ℝ} {K A J : Set U} {δ q : ℝ} {v : ℝ → U}

theorem near_crossing (h : Middle G Y K A) (hk : IsCompact K) (hg : Continuous G)
    (hd : ContDiff ℝ 1 D) (hy : ContDiff ℝ 1 Y)
    {x : U} (hx : x ∈ K) (ha : x ∈ A) (hj : IsClosed J) (hnot : x ∉ J) (δ : ℝ) :
    ∃ M : ℝ, ∀ᶠ u in 𝓝 x, ∀ (v : ℝ → U) (t q b : ℝ), v t = u →
      Arc G K v 0 b → t ∈ Icc 0 b → v 0 ∈ J → v b ∈ J → 0 < q →
      (∀ s ∈ Icc 0 b, v s ∈ A → |D (v s)/q - 1| < δ/40) →
      |D u - q| ≤ δ/40 * q + M*|Y u| := by
  obtain ⟨L,hL,hbound⟩ := arc_bound hk hg hd
  obtain ⟨c,hc,hc'⟩ := exists_between (h.up _ hx ha)
  have hlo : ∀ᶠ u in 𝓝 x, c < slope G Y u :=
    (slope_cont hg hy).continuousAt.eventually (lt_mem_nhds hc')
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp ((hlo.and (h.extend _ hx ha)).and (hj.isOpen_compl.mem_nhds hnot))
  have hcont : Continuous (fun u => L * (|Y u|/c) + dist u x) :=
    (continuous_const.mul (hy.continuous.abs.div_const _)).add (continuous_id.dist continuous_const)
  have h₀ : L * (|Y x|/c) + dist x x < ε := by simpa [h.plane x ha] using hε
  refine ⟨L/c,?_⟩
  filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h₀)] with u hu
  intro v t q b he hv ht hstart hend hq hread
  subst u
  have hloc (s : ℝ) (hs' : s ∈ Icc 0 b) (hs : |s-t| ≤ |Y (v t)|/c) : v s ∈ ball x ε := by
    apply mem_ball.mpr
    exact (dist_triangle _ (v t) _).trans_lt ((add_le_add_left
      ((hbound v b hv s t hs' ht).1.trans (mul_le_mul_of_nonneg_left hs hL.le)) _).trans_lt hu)
  have safe (s) (hs : |s-t| ≤ |Y (v t)|/c) : s ∈ Icc 0 b := by
    have lo := ht.1
    have hi := ht.2
    have hs' := abs_le.mp hs
    constructor
    · by_contra! hbad
      have he := hloc 0 ⟨le_rfl,lo.trans hi⟩ (abs_le.mpr ⟨by linarith,by linarith⟩)
      exact (hε' he).2 hstart
    by_contra! hbad
    have he := hloc b ⟨lo.trans hi,le_rfl⟩ (abs_le.mpr ⟨by linarith,by linarith⟩)
    exact (hε' he).2 hend
  obtain ⟨s,hs,he⟩ := zero_on (f := Y ∘ v) (g := fun t => slope G Y (v t)) hc (t := t)
    (fun s hs => ((hy.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s
      (hv s (safe s hs)).1)
    (fun s hs => (hε' (hloc s (safe s hs) hs)).1.1.le)
  have hs' := safe s hs
  have hm := hread s hs' ((hε' (hloc s hs' hs)).1.2 (hv s hs').2 he)
  rw [div_sub_one hq.ne',abs_div,abs_of_pos hq,div_lt_iff₀ hq] at hm
  have hterm : |D (v t) - D (v s)| ≤ L/c * |Y (v t)| := by
    rw [abs_sub_comm,div_mul_eq_mul_div,mul_div_assoc]
    exact (hbound v b hv s t hs' ht).2.trans (mul_le_mul_of_nonneg_left hs hL.le)
  exact (abs_sub_le _ (D (v s)) _).trans (by linarith)



end Stability.Homogeneous

