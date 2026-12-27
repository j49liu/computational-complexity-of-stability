import Stability.Section06.PeriodChartInspection
import Stability.Section07.NetworkData

/-! # Passing the three-dimensional chart to the network construction -/
noncomputable section
namespace Stability.Period.Routing.Chart
open Routing.Cross Set
open Radial.Lift (Probe readAt)
open Radial.Lift.Transport (Ray)

variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {k : ℝ} {B : Radial.Constants k}

/-- The sensor regions are chosen in the chart before the separating
polynomials are constructed. -/
structure Placement (d : Success) (L : Poly) (B : Radial.Constants k) where
  r : ℚ
  positive : 0 < (r : ℝ)
  width : B.w = 2 * Real.pi * (r:ℝ)
  regions : Radial.Lift.Sensor.Regions B.δ
  disjoint : Disjoint d.disk regions.slab
  planeA : ∀ x ∈ regions.A, read L x = 0
  planeB : ∀ x ∈ regions.B, read L x = 0

namespace Realized
variable (n : Realized d K T L) (b : Placement d L B) (c : ℚ)

def site : Probe.Site k where
  B := B
  L := probe n.H d.R d.W
  D := promote (n.gauge c)
  Y := promote L
  r := b.r
  pos := b.positive
  width := b.width
  R := b.regions
  meets a _ := (d.probe_oriented n.up a).1
  upward a _ := (d.probe_oriented n.up a).2
  away a _ x hr := by
    rw [probe_q] at hr
    exact Set.disjoint_left.mp b.disjoint (d.ray_mem hr)
  planeA _ x hx := by rw [read_promote]; exact b.planeA x hx
  planeB _ x hx := by rw [read_promote]; exact b.planeB x hx

theorem site_field (a : ℝ) (x : U) :
    Probe.field (n.site b c).L.G a x = eval n.G x :=
  probe_field _ _ _ _ _

theorem site_turn (e : ℕ) (x : U) :
    (n.site b c).turn e x = (b.r:ℝ) * read n.g x := by
  unfold Probe.Site.turn
  simp only [site,probe_g,read_promote,g]

theorem site_read (a : ℝ) (x : U) :
    readAt a x (n.site b c).D = (c:ℝ) * read n.Y x := by
  rw [site,read_promote,n.gauge_read]

theorem site_solves {a : ℝ} {γ : ℝ → U} (hx : ∀ t ∈ Law.segment, γ t ∈ n.V)
    (m : ℝ → ℝ) (hγ : ∀ t ∈ Law.segment,
      HasDerivAt γ (m t • Probe.field (n.site b c).L.G a (γ t)) t) :
    Law.Solves (along n.F γ) (read n.X ∘ γ) (read n.Y ∘ γ) :=
  n.transport hx m (by simpa only [site_field] using hγ)

theorem calibrated_site (a : Actions) {η : ℝ} (hη : η < B.δ/1000) :
    ∃ (c : ℚ) (τ : ℝ), 0 < τ ∧
      ∀ {ρ u v : ℝ} (w : List ℕ) {x : U}, 0 < ρ → |u| ≤ η → |v| ≤ η →
      n.Display a ρ w u v x → |n.F x .base - 1| < τ →
      ∀ e, |readAt ((n.site b c).param e) x (n.site b c).D / Angle.scale 1 ρ w.length - 1| <
        B.δ/40 := by
  obtain ⟨c,τ,hτ,h⟩ := n.calibrated a B.positive B.small hη
  refine ⟨c,τ,hτ,?_⟩
  intro ρ u v w x hρ hu hv hd he e
  rw [site_read,← n.gauge_read]
  exact h w hρ hu hv hd he

end Realized
end Stability.Period.Routing.Chart
