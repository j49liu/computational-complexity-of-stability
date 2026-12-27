import Stability.Section07.ChartWires
import Stability.Section07.ChartBiInfinite

/-! # Corollary 6.3

The word interpretation uses one graph run across the whole segment.
A fresh readout can end at any site, including an endpoint of the
segment. The midpoint graph uses the same construction. -/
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

open Stability.Radial.Lift.Transport (Ray)
variable {ε : ℝ}

namespace Route
variable {o} (u : o.Route ε)

def FiniteLifts : Prop :=
  ∃ (B : ℝ) (K : Set U), 0 < B ∧ IsCompact K ∧ K ⊆ o.v.active ∧
    ∀ {i a l k w}, Run (wireGraph p f) i a l k w →
      ∃ (D : ℝ) (γ : ℝ → U), 0 ≤ D ∧ D ≤ l.length * B ∧
        γ 0 = (u.net.site i).place o.width a ∧ γ D = (u.net.site k).place o.width w ∧
        (∀ t ∈ Icc 0 D, HasDerivAt γ (eval u.g.G (γ t)) t ∧ γ t ∈ K) ∧
        u.net.Trace o.width B γ D i a l k w

def Reads : Prop :=
  ∀ {a c : ℝ} {γ : ℝ → U} {i k : p.Q} {α β : E} {l : List (WireEdge p)} {j : ℕ},
    u.net.Path γ a i α l c k β → Sentinels (l.map (wireGraph p f).action) j →
      |read (u.g.gauge u.q) (γ c) / Angle.scale 1 (rho^m) j - 1| < ε/40

def Decodes : Prop :=
  ∀ {a c : ℝ} {γ : ℝ → U}, a ≤ c →
    (∀ t ∈ Icc a c, HasDerivAt γ (eval u.g.G (γ t)) t ∧ γ t ∈ o.v.active) →
    Ray (o.success.Q (γ a)) → Ray (o.success.Q (γ c)) →
    ∃ α β l, u.net.Path γ a p.start α l c p.start β ∧
      Run (wireGraph p f) p.start ((u.net.site p.start).read b α)
        l p.start ((u.net.site p.start).read b β)

theorem reads : u.Reads := by
  intro a c γ i k α β l j hp hs
  obtain ⟨he,hy,_⟩ := hp.finish
  rw [he]
  exact u.readout k β hy j (hp.sentinels o.width hs)

theorem decodes : u.Decodes := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  intro a c γ hac hγ ha hc
  have hb := And.intro (hγ c (right_mem_Icc.mpr hac)).2 (o.success.ray_mem hc)
  obtain ⟨α,hα,he⟩ := o.v.active_disk o.isolated o.width o.thin p.start o.positive rfl
    ⟨(hγ a (left_mem_Icc.mpr hac)).2,o.success.ray_mem ha⟩
  obtain ⟨β,hβ,he'⟩ := o.v.active_disk o.isolated o.width o.thin p.start o.positive rfl hb
  have hg : ContDiff ℝ 1 (eval u.g.G) := contDiff_pi.mpr
    (fun i => contDiff_iff_contDiffAt.mpr (read_smooth (u.g.G i)))
  exact ⟨α,β,Network.decode o.width u.distinct u.separated hg.locallyLipschitz
    (fun t ht => (hγ t ht).1) (u.ports hγ hb) (o.spacing.clear p.start) hac hα hβ he he'⟩

end Route

theorem Route.display {o : Setup p f m δ} (u : o.Route ε)
    {i k : p.Q} {a c : Bool → Word b} {l : List (WireEdge p)} {j : ℕ}
    (hr : Run (wireGraph p f) i a l k c) (hs : Sentinels (l.map (wireGraph p f).action) j) :
    |read (u.g.gauge u.q) ((u.net.site k).place o.width c) /
      Angle.scale 1 (rho^m) j - 1| < ε/40 := by
  apply u.readout k _ ((u.net.site k).recover c o.width).choose_spec.1
  change Signal (rho^m) δ ((u.net.site k).real ((u.net.site k).point o.width c)) j
  rw [Site.real_point]
  exact hr.signal o.width hs

theorem corollary_6_3 (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (hp : 0 < ε) (ht : ε < 1/100) :
    ∃ (m : ℕ) (δ : ℚ) (o : Setup p f m δ) (u : o.Route ε),
      (δ:ℝ) < ε/1000 ∧ o.Ready ∧ (∀ q ∈ closure o.v.active, o.success.Q q ≠ 0) ∧
      u.FiniteLifts ∧ u.net.Infinite o.width ∧ u.Reads ∧ u.Decodes := by
  let : Finite (WireEdge p) := WireEdge.finite p f
  obtain ⟨δ,hδ,hs⟩ := exists_rat_btwn (by positivity : (0:ℝ) < ε/1000)
  obtain ⟨m,hm,_,ha⟩ := Radial.large_power hp hδ (b+1)
  change 1000 < rho ^ m at hm
  have hw : Width b (rho^m) δ :=
    ⟨by linarith,hδ,by linarith,by simpa [Radial.Parameter.base,rho] using ha.le⟩
  obtain ⟨o,ho⟩ := ready p f hw (by linarith)
  obtain ⟨u⟩ := o.realize ho hp ht hs
  exact ⟨m,δ,o,u,hs,ho,o.clear_rim,u.net.lift o.width,u.net.infinite o.width,u.reads,u.decodes⟩

end Setup

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
