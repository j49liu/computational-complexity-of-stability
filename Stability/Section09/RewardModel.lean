import Stability.Section09.Reward
import Plane.Orbit

/-! Passing from angular estimates to physical trajectories. The orbit
representation and the angular reward dichotomy are explicit hypotheses. -/
noncomputable section
namespace Stability.Reward
open Set Filter Topology Plane

theorem Track.covers {q C : ℝ} {H R s : ℝ → ℝ} (h : Track q C H R s)
    (m : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : Track.clock m s a ≤ t) :
    ∃ u, a ≤ u ∧ Track.clock m s u = t := by
  obtain ⟨b,hb,htb⟩ := ((eventually_ge_atTop a).and
    ((h.clock_unbounded m).eventually (eventually_ge_atTop t))).exists
  have hc : ContinuousOn (Track.clock m s) (Icc a b) := fun u hu =>
    (h.clock_deriv m (ha.trans hu.1)).continuousWithinAt.mono
      (fun _ hy => ha.trans hy.1)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hb hc (show t ∈ Icc _ _ from ⟨ht,htb⟩)
  exact ⟨u,hu.1,he⟩

/-- Index n here represents the positive integer n+1. -/
def scale (n : ℕ) := (1/2:ℝ)^(n+1)/((n:ℝ)+1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (scale_pos n).le) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1))
  exact div_le_self (by positivity) (by simp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Linked (V : E → ℝ) (m : ℕ) (γ : ℝ → E) (s : ℝ → ℝ) :=
  ∀ t, 0 ≤ t → V (γ (Track.clock m s t)) = s t

structure Model (F : E → E) (V : E → ℝ) (P : ℕ → Prop) (m : ℕ) (C : ℝ) : Prop where
  lip : LocallyLipschitz F
  exists_sol : ∀ x, ∃ γ, ODE.Solves F x γ
  zero : V 0 = 0
  cont : ContinuousAt V 0
  dom : ∀ x, ‖x‖^2 ≤ 5 * V x
  tracks : ∀ x γ, ODE.Solves F x γ →
    (∀ t, 0 ≤ t → γ t = 0) ∨
     ∃ q H R s, Track q C H R s ∧ Linked V m γ s ∧
      ((∀ t, 0 ≤ t → H t = 0) ∨ (∃ n, ¬ P n ∧ q = scale n) ∨
        limsup (fun t => total (score H R) t / t) atTop ≤ -3)
  lift : ∀ n, ¬ P n → ∃ x γ H R s, ODE.Solves F x γ ∧
    Track (scale n) C H R s ∧ Linked V m γ s ∧ s 0 = scale n ∧
    ∀ t, 0 ≤ t → H t = 1 ∧ 4 ≤ R t

variable {F : E → E} {V : E → ℝ} {P : ℕ → Prop} {m : ℕ} {C : ℝ}
  {γ : ℝ → E} {x : E} {s : ℝ → ℝ}

theorem Linked.initial (hl : Linked V m γ s) (hg : ODE.Solves F x γ) : V x = s 0 := by
  simpa only [Track.clock,total_zero,hg.1] using hl 0 le_rfl

namespace Model
variable (h : Model F V P m C)
include h

theorem gain (hg : ODE.Solves F x γ) (t : ℝ) (ht : 0 ≤ t) :
    V (γ t) ≤ 4*C^2*V x := by
  rcases h.tracks _ _ hg with he | ⟨q,H,R,s,hs,hl,_⟩
  · rw [← hg.1,he _ ht,he 0 le_rfl,h.zero,mul_zero]
  obtain ⟨u,hu,rfl⟩ := hs.covers m (a := 0) le_rfl (t := t) (by simpa [Track.clock] using ht)
  rw [hl u hu,hl.initial hg]
  exact hs.gain hu

theorem stable : ODE.LS F := by
  intro ε hε
  have ht : Tendsto (fun x => 5 * (4*C^2*V x)) (𝓝 0) (𝓝 0) := by
    simpa [h.zero] using (h.cont.tendsto.const_mul (4*C^2)).const_mul 5
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ht.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨δ,hδ,fun x hx => ⟨h.exists_sol x,fun γ hγ t ht => ?_⟩⟩
  exact lt_of_pow_lt_pow_left₀ 2 hε.le ((h.dom _).trans_lt
    ((mul_le_mul_of_nonneg_left (h.gain hγ t ht) (by norm_num : (0:ℝ) ≤ 5)).trans_lt
      (hd (by simpa using hx : x ∈ Metric.ball 0 δ))))

private theorem by_track {q : ℝ} {H R : ℝ → ℝ} (hg : ODE.Solves F x γ)
    (hs : Track q C H R s) (hl : Linked V m γ s) (hz : Tendsto s atTop (𝓝 0)) :
    ODE.Basin F x := by
  refine ⟨γ,hg,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨a,ha⟩ := eventually_atTop.1
    (hz.eventually (gt_mem_nhds (show 0 < ε^2/5 by positivity)))
  filter_upwards [eventually_ge_atTop (Track.clock m s (max a 0))] with t ht
  obtain ⟨u,hu,rfl⟩ := hs.covers m (le_max_right _ _) ht
  have hd := h.dom (γ (Track.clock m s u))
  rw [hl u ((le_max_right _ _).trans hu)] at hd
  rw [dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (hd.trans_lt
    (by linarith [ha u ((le_max_left _ _).trans hu)]))


theorem basin (hx : ∀ n, ¬ P n → 2*C*V x ≤ scale n) : ODE.Basin F x := by
  obtain ⟨γ,hg⟩ := h.exists_sol x
  rcases h.tracks _ _ hg with he | ⟨q,H,R,s,hs,hl,hcase⟩
  · exact ⟨γ,hg,tendsto_const_nhds.congr'
      ((eventually_ge_atTop 0).mono fun t ht => (he t ht).symm)⟩
  apply h.by_track hg hs hl
  rcases hs.label.eq_or_lt with hz | hp
  · exact hs.degenerate (.inl hz.symm)
  rcases hcase with he | ⟨n,hn,rfl⟩ | hm
  · exact hs.degenerate (.inr he)
  · exact hs.small (by rw [← hl.initial hg]; exact hx n hn)
  exact hs.mean_negative hp hm

theorem missing (n : ℕ) (hn : ¬ P n) : ∃ x, V x = scale n ∧ ¬ ODE.Basin F x := by
  obtain ⟨x,γ,H,R,s,hg,hs,hl,hi,hh⟩ := h.lift n hn
  refine ⟨x,(hl.initial hg).trans hi,?_⟩
  rintro ⟨η,hη,ht⟩
  have hu : Tendsto γ atTop (𝓝 0) :=
    ht.congr' ((eventually_ge_atTop 0).mono fun t h' => hη.unique hg h.lip h')
  have hv := (h.cont.tendsto.comp hu).comp (hs.clock_unbounded m)
  rw [h.zero] at hv
  exact hs.persistent_not_tendsto (scale_pos n) hi.ge hh
    (hv.congr' ((eventually_ge_atTop 0).mono fun t h' => hl t h'))

theorem las : ODE.LAS F ↔ {n | ¬ P n}.Finite := by
  constructor
  · rintro ⟨_,δ,hδ,hb⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (scale_limit.eventually (gt_mem_nhds (show 0 < δ^2/5 by positivity)))
    apply (finite_Iio N).subset
    intro n hn
    obtain ⟨x,he,hf⟩ := h.missing n hn
    change n < N
    apply lt_of_not_ge
    intro hn'
    apply hf
    apply hb
    apply lt_of_pow_lt_pow_left₀ 2 hδ.le
    exact (h.dom x).trans_lt (by rw [he]; linarith [hN n hn'])
  intro hf
  have ht : Tendsto (fun x => 2*C*V x) (𝓝 0) (𝓝 0) := by
    simpa [h.zero] using h.cont.tendsto.const_mul (2*C)
  have hev : ∀ᶠ x in 𝓝 (0:E), ∀ n ∈ {n | ¬ P n}, 2*C*V x < scale n :=
    hf.eventually_all.mpr (fun n _ => ht.eventually (gt_mem_nhds (scale_pos n)))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hev
  exact ⟨h.stable,δ,hδ,fun x hx => h.basin fun n hn =>
    (hd (by simpa using hx : x ∈ Metric.ball 0 δ) n hn).le⟩

theorem gas : ODE.GAS F ↔ ∀ n, P n := by
  constructor
  · intro hg n
    by_contra hn
    obtain ⟨x,_,hx⟩ := h.missing n hn
    exact hx (hg.2 x)
  intro hp
  exact ⟨h.stable,fun _ => h.basin fun n hn => (hn (hp n)).elim⟩

end Model

end Stability.Reward
