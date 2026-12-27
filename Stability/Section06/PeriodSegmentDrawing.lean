import Stability.Section06.PeriodSegmentLift
import Stability.Section06.PeriodSegmentSlice

/-! # Realization of a finite graph from fixed smooth data

The slices and passages are chosen in the reference chart. Every
sufficiently close tracked realization gives all their inverses and
all the pulled back fields simultaneously. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Stack Routing.Cross Metric
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions} {X Y : U → ℝ}

variable {V J : Type} {g : Graph V J b}

structure Drawing (d : Success) (K N : Set U) (M : Set (U × Form))
    (p : U → Z) (a : Actions) (R η : ℝ) (g : Graph V J b) where
  slice : V → Slice K N η
  tube : ∀ j, TubeData d K M p a R η (g.action j)
  start : ∀ j, ∀ x ∈ port R η (g.action j), (tube j).embed (0,x) = (slice (g.src j)).face x
  finish : ∀ j, ∀ x ∈ port R η (g.action j),
    (tube j).embed (1,x) = (slice (g.dst j)).face (act R (g.action j) x)
  inside : ∀ j, MapsTo (tube j).embed (Icc (0:ℝ) 1 ×ˢ core R η (g.action j)) N

namespace Drawing
variable (D : Drawing d K N M p a R η g)

structure Nominal (X Y : U → ℝ) : Prop where
  sites : ∀ i, (D.slice i).Valid a p X Y
  smooth : ∀ j, ∀ z ∈ (D.tube j).region,
    ContDiffAt ℝ 1 (decoder (D.tube j).embed p (D.tube j).response)
      (Tube.input (Tube.center (D.tube j).embed p X Y z))
  values : ∀ j, ∀ z ∈ (D.tube j).time ×ˢ port R η (g.action j),
    (X ((D.tube j).embed z),Y ((D.tube j).embed z)) = (D.tube j).response z z.2

def controlled (n : Realized d K M L) (j : J) :=
  Control (D.tube j).time (port R η (g.action j))
    (corrected n (D.tube j).embed p (D.tube j).response) (radius R η)

structure Bounds (n : Realized d K M L) : Prop where
  sites : ∀ i, (D.slice i).Bound n p a R
  passages : ∀ j, D.controlled n j

theorem uniform [Finite V] [Finite J] (h : Width b R η) (hg : Tube.Smooth K p X Y)
    (hv : D.Nominal X Y) (L : Poly) :
    ∃ ε > 0, ∀ n : Realized d K M L,
      Close K ε p n.F → Close K ε X (read n.X) → Close K ε Y (read n.Y) → D.Bounds n := by
  let good (ε : ℝ) (P : Realized d K M L → Prop) := ∀ n : Realized d K M L,
    Close K ε p n.F → Close K ε X (read n.X) → Close K ε Y (read n.Y) → P n
  have small {P : Realized d K M L → Prop} {δ : ℝ} (hδ : 0 < δ) (hc : good δ P) :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), good ε P := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ε he
    intro n hF hX hY
    exact hc n (fun x hx => (hF x hx).trans he) (fun x hx => (hX x hx).trans he)
      (fun x hx => (hY x hx).trans he)
  have hv₁ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, good ε (fun n => (D.slice i).Bound n p a R) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨δ,hδ,hc⟩ := (D.slice i).control h hg (hv.sites i)
    exact small hδ (fun n => hc n)
  have hv₂ : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ j, good ε (fun n => D.controlled n j) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨δ,hδ,hc⟩ := (D.tube j).control h hg (hv.smooth j) (hv.values j)
    exact small hδ (fun n => hc n)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,he,hv₁,hv₂⟩ := (hp.and (hv₁.and hv₂)).exists
  exact ⟨ε,he,fun n hF hX hY =>
    ⟨fun i => hv₁ i n hF hX hY,fun j => hv₂ j n hF hX hY⟩⟩

def network (h : Width b R η) (ht : n.Tracks p) (hc : D.Bounds n) :
    Network N (eval n.G) R η g where
  site i := (D.slice i).site (hc.sites i)
  tube j := (D.tube j).passage h ht (hc.passages j)
    ((D.slice _).aligned (hc.sites (g.src j))) ((D.slice _).aligned (hc.sites (g.dst j)))
    (D.inside j) (D.start j) (D.finish j)

end Drawing

end Stability.Period.Routing.Chart.Segment
