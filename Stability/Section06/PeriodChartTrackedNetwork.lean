import Stability.Section06.PeriodChartWalk

/-! # Uniform tracking and both inspections on one polynomial field

The compact approximation tolerance is chosen once. Each track uses
the same retraction to define its corrected affine response, including
the portions meeting the inspection sections and the success disk. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set Filter Topology

variable {K S : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {p : U → Z} {X Y : U → ℝ} {a : Actions}

/-- At inspection points only the prescribed base and angle are fixed.
The two radii may vary. -/
theorem tracked_network (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (hp : ∀ x ∈ K, ContDiffAt ℝ 2 p x)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ t ∈ T, t.1 ∈ K)
    (hf : ∀ t ∈ T, Frame a p X Y t.1 t.2) (hd : d.disk ⊆ K)
    (hfd : ∀ x ∈ d.disk, Frame a p X Y x vertical)
    {δ η : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/100) (hη : η < δ/1000)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (n : Realized d K T L) (c : ℚ), n.Tracks p ∧
      Close K ε p n.F ∧ Close K ε X (read n.X) ∧ Close K ε Y (read n.Y) ∧
      ∀ x ∈ K, read L x = 0 → p x .base = 1 →
      ∀ (ρ u v : ℝ) (w : List ℕ), 0 < ρ → |u| ≤ η → |v| ≤ η →
        n.codes p a x true = Angle.encode ρ (w ++ [1]) u →
        n.codes p a x false = Angle.encode ρ (w ++ [2]) v →
        |read (n.gauge c) x / Angle.scale 1 ρ w.length - 1| < δ/40 := by
  have hc (x) (h' : x ∈ K) := h.curves x (hs h')
  have hv (x) (h' : x ∈ K) := h.surface x (hs h')
  obtain ⟨α,hα,hfit⟩ := fit_compact hk
    (show ContinuousOn p K from fun x hx => (hp _ hx).continuousAt.continuousWithinAt) hc hv
  obtain ⟨c,τ,hτ,hc₀⟩ := a.display_prefix hδ hδ' hη
  obtain ⟨n,hF,hX,hY⟩ := realize h hk hs hz hx hy ht hsub hf hd hfd
    (lt_min he (lt_min hα (lt_min hτ zero_lt_one)))
  have hh : n.Tracks p :=
    ⟨hfit _ (fun x hx => (lt_min_iff.mp (lt_min_iff.mp (hF x hx)).2).1),hc,hv,hp⟩
  refine ⟨n,c,hh,fun x h' => (lt_min_iff.mp (hF x h')).1,
    fun x h' => (lt_min_iff.mp (hX x h')).1,fun x h' => (lt_min_iff.mp (hY x h')).1,?_⟩
  intro x h' hL hb ρ u v w hρ hu hv h₁ h₂
  have he' : |n.F x .base - 1| < min τ 1 := by
    conv_lhs => rw [← hb,← Real.dist_eq,dist_comm]
    have hh := (lt_min_iff.mp (lt_min_iff.mp (hF x h')).2).2
    rw [Prod.dist_eq,max_lt_iff] at hh
    exact (dist_le_pi_dist _ _ _).trans_lt hh.1
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp he'
  have hn : 0 < n.F x .base := by linarith [(abs_lt.mp h₄).1]
  obtain ⟨P,f,hi,hb',hg,hr⟩ := hh.display a h' (hz x h' hL).self_of_nhds hb hL hn h₁ h₂
  have hw := (hg.invariant _ _).mp hr
  rw [Pull.Param.travel_cons] at hw
  obtain ⟨z,⟨A,B,h₀,hZ,hB⟩,he⟩ := hw
  change n.response x = z at he
  have he'' : B 1 = read n.Y x := congrArg Prod.snd (hZ.trans he.symm)
  rw [Realized.gauge_read,← he'']
  exact hc₀ w hρ hu hv (fun t ht => ⟨hi.pos _ ht,(hi.path _ ht).V.differentiableAt_one⟩)
    hi.one (hi.vertical hB) (congrArg Prod.snd h₀) (by rwa [hb'])

end Stability.Period.Routing.Chart
