import Stability.Section07.Marks
import Stability.AppendixA.PortWalk
import Stability.Section07.Barrier

/-! From radial passages to the two attraction tests. The hypotheses
separate the undecidability input, the chart dynamics and the radial loss. -/
noncomputable section
namespace Stability.Radial
open Plane Rates.Universal Filter Topology PortWalk

/-- A machine for which an infinite run from some configuration
detects a missing integer. The configuration type may vary with n. -/
structure Machine (e n : ℕ) where
  V : Type
  [top : TopologicalSpace V]
  [compact : CompactSpace V]
  [hausdorff : T2Space V]
  next : V → Option V
  ports : Ports next
  closed : IsClosed {p : V × V | next p.1 = some p.2}
  detects : (∃ v, Infinite next v) ↔ ¬ U e n

attribute [local instance] Machine.top Machine.compact Machine.hausdorff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {e : ℕ} {S : Scales} {r : E → ℝ} {K : ℝ}

/-- A trace for a path bounded away from zero. The transition requirement
applies only to epochs whose input stays fixed from some time on. -/
def Inspections (S : Scales) (M : ∀ n, Machine e n) (s : ℝ → ℝ) :=
  ∃ (t : ℕ → ℝ) (f : ℕ → ℕ), (∀ i, 0 ≤ t i) ∧
    (∀ i, Mark S (f i) (s (t i))) ∧
    (∀ i, s (t (i+1)) ≤ S.M * s (t i)) ∧
    ∀ n, (∀ᶠ i in atTop, f i = n) →
      ∃ p : ℕ → (M n).V × ℕ, ∀ i, (M n).ports.step (p i) = some (p (i+1))

/-- The path lifted from a genuine two-sided computation starts at
squared radius Q. The constants here may be supplied by the uniform
cost estimate in Barrier. -/
def Protected (Q : ℝ) (u : ℝ → ℝ) :=
  ∃ δ w L v D, 0 < δ ∧ 0 < w ∧ w < δ / 100 ∧ 0 < v ∧ 0 ≤ L ∧
    L * D < v * (w / 2) ∧ ∀ t : ℝ, 0 ≤ t → Barrier.Trace Q δ w L v D (u t)

/-- K is the allowed gain in radius. The segment estimates and marks
use squared radii. No stability or basin predicate occurs in these data. -/
structure Model (F : E → E) (r : E → ℝ) (K : ℝ) (S : Scales)
    (M : ∀ n, Machine e n) : Prop where
  lip : LocallyLipschitz F
  exists_sol : ∀ x, ∃ γ, ODE.Solves F x γ
  zero : r 0 = 0
  cont : ContinuousAt r 0
  dom : ∀ x, ‖x‖ ≤ r x
  gain : 0 < K
  segments : ∃ H, 0 ≤ H ∧ H ≤ K^2 ∧ H * S.b * H ≤ K^2 * S.a ∧
    ∀ x γ, ODE.Solves F x γ → ∀ u t : ℝ, 0 ≤ u → u ≤ t →
      Segment S H (r (γ u) ^ 2) (r (γ t) ^ 2)
  inspect : ∀ x γ, ODE.Solves F x γ → (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ r (γ t)) →
    Inspections S M (fun t => r (γ t) ^ 2)
  lift : ∀ n, (∃ p, TwoSided (M n).ports.step p) →
    ∃ x γ, ODE.Solves F x γ ∧ r x ^ 2 = S.q n ∧ Protected (S.q n) (r ∘ γ)

namespace Model
variable {M : ∀ n, Machine e n} (h : Model F r K S M)
include h

theorem growth {x : E} {γ : ℝ → E} (hγ : ODE.Solves F x γ)
    {u t : ℝ} (hu : 0 ≤ u) (ht : u ≤ t) : r (γ t) ≤ K * r (γ u) := by
  obtain ⟨H,hH,hK,hr,hs⟩ := h.segments
  have hg := segment_bound S (sq_nonneg _) hH hK hr (hs x γ hγ u t hu ht)
  rw [← mul_pow] at hg
  exact le_of_sq_le_sq hg (mul_nonneg h.gain.le ((norm_nonneg _).trans (h.dom _)))

theorem small {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, ‖x‖ < δ → K * r x < ε := by
  have ht : Tendsto (fun x => K * r x) (𝓝 (0:E)) (𝓝 0) := by
    simpa [h.zero] using h.cont.tendsto.const_mul K
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
  exact ⟨δ,hδ,fun x hx => hd (by simpa using hx : x ∈ Metric.ball 0 δ)⟩

theorem stable : ODE.LS F := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h.small hε
  refine ⟨δ,hδ,fun x hx => ⟨h.exists_sol x,fun γ hγ t ht => ?_⟩⟩
  exact (h.dom _).trans_lt ((h.growth hγ le_rfl ht).trans_lt (by simpa [hγ.1] using hd x hx))

theorem floor_of_failure {x : E} (hx : ¬ ODE.Basin F x) {γ : ℝ → E}
    (hγ : ODE.Solves F x γ) : ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → c ≤ r (γ t) := by
  by_contra! hs
  apply hx
  refine ⟨γ,hγ,Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  obtain ⟨u,hu,hsmall⟩ := hs (ε / K) (div_pos hε h.gain)
  filter_upwards [eventually_ge_atTop u] with t ht
  rw [dist_zero_right]
  exact (h.dom _).trans_lt ((h.growth hγ hu ht).trans_lt
    ((lt_div_iff₀' h.gain).mp hsmall))

theorem missing {x : E} (hx : ¬ ODE.Basin F x) :
    ∃ n, ¬ U e n ∧ S.a * S.q n ≤ (K * r x) ^ 2 := by
  obtain ⟨γ,hγ⟩ := h.exists_sol x
  obtain ⟨c,hc,hc'⟩ := h.floor_of_failure hx hγ
  obtain ⟨t,f,ht,hm,hg,hr⟩ := h.inspect x γ hγ ⟨c,hc,hc'⟩
  obtain ⟨n,hn⟩ := constant_tail S (sq_pos_of_pos hc) hm
    (fun i => pow_le_pow_left₀ hc.le (hc' _ (ht i)) 2) hg
  obtain ⟨p,hp⟩ := hr n hn
  have hu := (M n).detects.mp (((M n).ports.infinite_iff_walk (M n).closed).mpr
    ⟨_,p,rfl,hp⟩)
  obtain ⟨i,hi⟩ := hn.exists
  refine ⟨n,hu,?_⟩
  rw [← hi]
  have hb := h.growth hγ le_rfl (ht i)
  rw [hγ.1] at hb
  exact (hm i).1.trans (pow_le_pow_left₀ ((norm_nonneg _).trans (h.dom _)) hb 2)

theorem witness (n : ℕ) (hn : ¬ U e n) :
    ∃ x, ‖x‖ ^ 2 ≤ S.q n ∧ ¬ ODE.Basin F x := by
  have hi := ((M n).ports.twoSided_iff_walk (M n).closed).mp ((M n).detects.mpr hn)
  obtain ⟨x,γ,hγ,hx,δ,w,L,v,D,hδ,hw,hs,hv,hL,hl,hp⟩ := h.lift n hi
  refine ⟨x,hx ▸ pow_le_pow_left₀ (norm_nonneg _) (h.dom x) 2,?_⟩
  rintro ⟨η,hη,ht⟩
  have hc : Tendsto γ atTop (𝓝 0) := ht.congr'
    ((eventually_ge_atTop 0).mono fun _ h0 => hη.unique hγ h.lip h0)
  apply Barrier.not_tendsto_zero hp (S.pos n) hδ hw hs hv hL hl
  simpa [h.zero] using h.cont.tendsto.comp hc

theorem gas : ODE.GAS F ↔ Index.Total e := by
  constructor
  · intro hg n
    by_contra hn
    obtain ⟨x,_,hx⟩ := h.witness n hn
    exact hx (hg.2 x)
  intro hu
  refine ⟨h.stable,fun x => ?_⟩
  by_contra hx
  obtain ⟨n,hn,_⟩ := h.missing hx
  exact hn (hu n)

theorem las : ODE.LAS F ↔ Index.Cofinite e := by
  constructor
  · rintro ⟨_,δ,hδ,hd⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp (S.small.eventually (gt_mem_nhds (sq_pos_of_pos hδ)))
    apply (Set.finite_Iio N).subset
    intro n hn
    obtain ⟨x,hx,hb⟩ := h.witness n hn
    exact lt_of_not_ge fun he => hb (hd x (lt_of_pow_lt_pow_left₀ 2 hδ.le (hx.trans_lt (hN n he))))
  intro hf
  obtain ⟨N,hN⟩ := Set.Finite.bddAbove hf
  obtain ⟨δ,hδ,hd⟩ := h.small (Real.sqrt_pos.mpr (mul_pos S.lower (S.pos N)))
  refine ⟨h.stable,δ,hδ,fun x hx => ?_⟩
  by_contra hb
  obtain ⟨n,hn,hb'⟩ := h.missing hb
  have hp := mul_nonneg h.gain.le ((norm_nonneg _).trans (h.dom x))
  exact (Real.lt_sqrt hp |>.mp (hd _ hx)).not_ge
    ((mul_le_mul_of_nonneg_left (S.decreasing (hN hn)) S.lower.le).trans hb')

end Model
end Stability.Radial
