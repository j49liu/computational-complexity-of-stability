import Stability.Section06.PeriodChartPatch
import Stability.Section06.PeriodChartSite

/-! # Realizing the two inspection sections and the global marker together

The calibration and approximation tolerance are fixed before the
polynomial is chosen. At each vertex the reference map is constant.
This supplies the tolerance needed by the explicit connectors and
both inspection sections. -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Filter Topology Set
open Radial.Lift (readAt)

variable {K S : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {k : ℝ} {B : Radial.Constants k}
    {p : U → Z} {X Y : U → ℝ} {a : Actions} {z : Z}

def Measured (b : Placement d L B) (n : Realized d K T L) (c : ℚ)
    (a : Actions) (z : Z) (η : ℝ) : Prop :=
  ∀ x ∈ b.regions.A ∪ b.regions.B, ∀ (ρ u v : ℝ) (w : List ℕ),
    0 < ρ → |u| ≤ η → |v| ≤ η →
    n.Vertex a z x (Angle.encode ρ (w ++ [1]) u, Angle.encode ρ (w ++ [2]) v) →
    ∀ e, |readAt ((n.site b c).param e) x (n.site b c).D / Angle.scale 1 ρ w.length - 1| <
      B.δ/40

def Constant (p : U → Z) (z : Z) (K : Set U) := {x ∈ K | p x = z}

theorem close_vertex {ε : ℝ} {F : U → Z} (h : Close K ε p F) {x : U}
    (hx : x ∈ Constant p z K) : dist (F x) z < ε := by
  have he := h x hx.1
  rw [Prod.dist_eq,max_lt_iff] at he
  rw [← hx.2,dist_comm]
  exact he.1

theorem calibrate_sections (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ t ∈ T, t.1 ∈ K)
    (hf : ∀ t ∈ T, Frame a p X Y t.1 t.2) (hd : d.disk ⊆ K)
    (hfd : ∀ x ∈ d.disk, Frame a p X Y x vertical)
    (M : Set U) (hp : ∀ x ∈ M, read L x = 0) (hv : M ⊆ Constant p z K)
    (hn : Negative z) (hu : z .angle = 0) (hb : z .base = 1)
    {η : ℝ} (hη : η < B.δ/1000) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : Realized d K T L) (c : ℚ),
      Close K ε p n.F ∧ Close K ε X (read n.X) ∧ Close K ε Y (read n.Y) ∧
      (∀ x ∈ M, ∀ (ρ u v : ℝ) (w : List ℕ),
        0 < ρ → |u| ≤ η → |v| ≤ η →
        n.Vertex a z x (Angle.encode ρ (w ++ [1]) u, Angle.encode ρ (w ++ [2]) v) →
          |read (n.gauge c) x / Angle.scale 1 ρ w.length - 1| < B.δ/40) ∧
      (∀ x ∈ Constant p z K, ∃! u, n.Vertex a z x u) ∧
      ∀ (γ : ℝ → U) (m : ℝ → ℝ), (∀ t ∈ Law.segment, γ t ∈ Constant p z K) →
        (∀ t ∈ Law.segment, ContDiffAt ℝ 2 γ t) →
        (∀ t ∈ Law.segment, HasDerivAt γ (m t • eval n.G (γ t)) t) →
        ∀ u v, n.Vertex a z (γ 0) u → n.Vertex a z (γ 1) v → u = v := by
  obtain ⟨δ,hδ,hr⟩ := hn.near
  obtain ⟨c,τ,hτ,hc⟩ := a.display_prefix B.positive B.small hη
  obtain ⟨n,hF,hX,hY⟩ := realize h hk hs hz hx hy ht hsub hf hd hfd (lt_min he (lt_min hδ hτ))
  have hh (x) (h' : x ∈ Constant p z K) : Negative (n.F x) ∧
      ∀ t ∈ Law.segment, line z (n.F x) t ∈ Patch :=
    hr _ (lt_min_iff.mp (lt_min_iff.mp (close_vertex hF h')).2).1
      (n.clear.valid.curves x (n.subset h'.1))
  refine ⟨n,c,fun x h' => (lt_min_iff.mp (hF x h')).1,fun x h' => (lt_min_iff.mp (hX x h')).1,
    fun x h' => (lt_min_iff.mp (hY x h')).1,?_,?_,?_⟩
  · intro x h' ρ u v w hρ hu' hv' hread
    have h₁ : read L x = 0 := hp _ h'
    have hi := connect_inspection (hh x (hv h')).2 hu (n.plane x h₁) hb
    have h₂ : |n.F x .base - 1| < τ := by
      rw [← hb,← Real.dist_eq]
      exact (dist_le_pi_dist _ _ _).trans_lt
        (lt_min_iff.mp (lt_min_iff.mp (close_vertex hF (hv h'))).2).2
    obtain ⟨r,⟨f,g,h₀,h₃,ht⟩,h₄⟩ := hread
    change n.response x = r at h₄
    have h₅ : g 1 = read n.Y x := congrArg Prod.snd (h₃.trans h₄.symm)
    rw [n.gauge_read,← h₅]
    exact hc w hρ hu' hv' (fun t ht => ⟨hi.pos t ht,
      (hi.path t ht).V.differentiableAt one_ne_zero⟩) hi.one (hi.vertical ht)
      (congrArg Prod.snd h₀) (by simpa only [connect,branch,line_right] using h₂)
  · intro x h'
    obtain ⟨u,he⟩ := n.reads_iff (P:=[connect z (n.F x)]) (by
      simpa only [List.forall_mem_singleton] using connect_path (hh x h').2) a x
    exact ⟨u,(he _).mpr rfl,fun v hv => (he v).mp hv⟩
  intro γ m hγ h₂ h₃ u v h₁ h₄
  have hi (t) (ht : t ∈ Law.segment) := n.subset (hγ t ht).1
  exact n.moving_conserved hi m h₃
    (.one (n.film_strip hi h₂ (fun t ht => (hh _ (hγ t ht)).2)))
    (n.film_fixed z γ) (n.film_trace z (fun t ht => (hh _ (hγ t ht)).1))
    h₁ h₄ (fun t ht => (h₂ t ht).of_le (by norm_num))

theorem network (h : Paths S p) (hk : IsCompact K) (hs : K ⊆ S)
    (hz : ∀ x ∈ K, read L x = 0 → ∀ᶠ w in 𝓝 x, p w .angle = 0)
    (hx : ∀ x ∈ K, ContDiffAt ℝ 1 X x) (hy : ∀ x ∈ K, ContDiffAt ℝ 1 Y x)
    (ht : IsCompact T) (hsub : ∀ t ∈ T, t.1 ∈ K)
    (hf : ∀ t ∈ T, Frame a p X Y t.1 t.2) (hd : d.disk ⊆ K)
    (hfd : ∀ x ∈ d.disk, Frame a p X Y x vertical)
    (b : Placement d L B) (hv : b.regions.A ∪ b.regions.B ⊆ Constant p z K)
    (hn : Negative z) (hu : z .angle = 0) (hb : z .base = 1)
    {η : ℝ} (hη : η < B.δ/1000) {ε : ℝ} (he : 0 < ε) :
    ∃ (n : Realized d K T L) (c : ℚ),
      Close K ε p n.F ∧ Close K ε X (read n.X) ∧ Close K ε Y (read n.Y) ∧
      Measured b n c a z η ∧
      (∀ x ∈ Constant p z K, ∃! u, n.Vertex a z x u) ∧
      ∀ (γ : ℝ → U) (m : ℝ → ℝ), (∀ t ∈ Law.segment, γ t ∈ Constant p z K) →
        (∀ t ∈ Law.segment, ContDiffAt ℝ 2 γ t) →
        (∀ t ∈ Law.segment, HasDerivAt γ (m t • eval n.G (γ t)) t) →
        ∀ u v, n.Vertex a z (γ 0) u → n.Vertex a z (γ 1) v → u = v := by
  obtain ⟨n,c,hF,hX,hY,hm,hr,hg⟩ := calibrate_sections h hk hs hz hx hy ht hsub hf hd hfd _
    (fun x hx => hx.elim (b.planeA x) (b.planeB x)) hv hn hu hb hη he
  refine ⟨n,c,hF,hX,hY,?_,hr,hg⟩
  intro x hx ρ u v w hρ hl hr hv e
  rw [n.site_read,← n.gauge_read]
  exact hm x hx ρ u v w hρ hl hr hv

end Stability.Period.Routing.Chart
