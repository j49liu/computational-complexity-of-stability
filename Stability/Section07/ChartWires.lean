import Stability.Section06.PeriodSegmentRim
import Stability.Section06.PeriodSegmentReady
import Stability.Section06.PeriodSegmentInspection
import Stability.Section07.ChartWindows

/-! # Finite executions and one common polynomial readout

Every site lies in the inspection plane. This lets a fresh display
terminate at any vertex of the wire graph. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

namespace Setup
variable {δ : ℚ} (o : Setup p f m δ)

variable (h : o.Ready)

abbrev Field := Realized o.success (o.v.work o.v.rooms) (o.v.directions o.v.rooms) inspection

theorem clear_rim : ∀ q ∈ closure o.v.active, o.success.Q q ≠ 0 :=
  fun _ hu => o.v.closure_marker o.isolated o.width o.thin p.start o.positive rfl hu

theorem inspect_site (g : o.Field) (ht : g.Tracks o.r) (hc : o.data.drawing.Bounds g)
    (i : p.Q) : InspectionSite g o.r o.s.actions
      ((o.data.drawing.network o.width ht hc).site i) := by
  intro u hu
  have hz : ((0,u) : Box) ∈ room δ := span_subset o.width.positive ⟨by norm_num [span],hu⟩
  have hh := o.room_constant (mem_iUnion.mpr ⟨i,(0,u),hz,rfl⟩)
  refine ⟨hh.1,read_inspection (o.v.atSite i (0,u)),?_,?_⟩
  · change o.r (o.v.atSite i (0,u)) .base = 1
    rw [hh.2]
    rfl
  funext j
  have ha := ((o.gate i).exit o.data.drawing o.width ht hc).aligned u hu
  rw [Site.real,Function.comp_apply,← ha,pair_index]

/-- Rational field, decoder, and success test with the same active set. -/
structure Route (o : Setup p f m δ) (ε : ℝ) where
  g : o.Field
  q : ℚ
  tracks : g.Tracks o.r
  bounds : o.data.drawing.Bounds g
  readout : ∀ i, ∀ x ∈ square δ, ∀ j,
    let t := (o.data.drawing.network o.width tracks bounds).site i
    Signal (rho^m) δ (t.real x) j →
      |read (g.gauge q) (t.embed x) / Angle.scale 1 (rho^m) j - 1| < ε/40

include h in
theorem realize {ε : ℝ} (hp : 0 < ε) (ht : ε < 1/100) (hδ : (δ:ℝ) < ε/1000) :
    Nonempty (o.Route ε) := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  let d := o.installed.reference.frameData o.hx o.hy h.1.choose_spec.2 h.1.choose_spec.1 o.disk
  have hg : Tube.Smooth d.W d.p d.X d.Y :=
    ⟨fun x hx => d.paths.smooth x (d.covered hx),d.smoothX,d.smoothY⟩
  have hm := o.data.drawing.nominal o.prescribed hg (fun x hx => d.paths.curves x (d.covered hx))
    (fun x hx => d.paths.surface x (d.covered hx))
  obtain ⟨a,ha,hc⟩ := o.data.drawing.uniform o.width hg hm d.plane
  obtain ⟨g,q,hr,hF,hX,hY,hi⟩ := tracked_network d.paths d.compact d.covered h.2 d.strip
    d.smoothX d.smoothY d.directions d.work d.frames d.member d.disk hp ht hδ ha
  let hb := hc g hF hX hY
  refine ⟨⟨g,q,hr,hb,?_⟩⟩
  intro i u hu j t
  rintro ⟨w,a,c,rfl,ha,hc,h₁,h₂⟩
  obtain ⟨hk,hl,hm,he⟩ := o.inspect_site g hr hb i u hu
  refine hi _ hk hl hm (rho^m) a c w (by linarith [o.width.large]) ha hc ?_ ?_
  · exact (congrFun he true).trans h₁
  · exact (congrFun he false).trans h₂

namespace Route
variable {o} {ε : ℝ} (u : o.Route ε)

def net := o.data.drawing.network o.width u.tracks u.bounds

theorem distinct : u.net.Distinct := o.spacing.distinct o.width u.tracks u.bounds

theorem separated : ∀ j, (u.net.tube j).Separated :=
  o.spacing.separated o.width u.tracks u.bounds

theorem inspect (i : p.Q) : InspectionSite u.g o.r o.s.actions (u.net.site i) :=
  o.inspect_site u.g u.tracks u.bounds i

theorem ports {a c : ℝ} {γ : ℝ → U}
    (hγ : ∀ t ∈ Icc a c, HasDerivAt γ (eval u.g.G (γ t)) t ∧ γ t ∈ o.v.active)
    (hc : γ c ∈ o.v.active ∩ o.success.disk) :
    u.net.Ports γ a c :=
  ExitBox.ports u.tracks (fun _ hz => o.clear_rim _ (subset_closure hz)) o.width
    (fun i => (o.gate i).exit o.data.drawing o.width u.tracks u.bounds) hγ hc

end Route

end Setup

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
