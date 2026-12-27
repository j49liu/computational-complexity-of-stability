import Stability.Section07.ChartSectionsGauge
import Stability.Section06.PeriodSegmentExit

/-! # Local tests for the inspection sections

An inspection is specified by the image of a site and by exclusion
of the rest of the compact network. The field and the gauge use the
same reference map. Neither port selection nor a sensor reading is
assumed for any solution. -/
noncomputable section
namespace Stability.Radial.Lift.Chart
open Set Counter.Print WindowCode Panel
open Stability.Period.Routing.Chart.Segment
open Stability.Period.Routing.Cross (eval)
open FrameData
variable {K η : ℝ} {F : Constants K} {d : FrameData} {m b : ℕ} {H : Type}
  {g : d.Field} {W : d.Windows} {a : Circuit m H} {f : Symbol m H ≃ Stack.Letter b}

def window (W : d.Windows) (i : Bool) : Set U := if i then W.B else W.A

structure Boxes (g : d.Field) (W : d.Windows) (F : Constants K) (η : ℝ)
    (a : Circuit m H) (f : Symbol m H ≃ Stack.Letter b) (watch : Set Bool) where
  net : Period.Routing.Chart.Segment.Network W.N (eval g.G)
    (Parameter.base ^ F.m) η (wireGraph a f)
  distinct : net.Distinct
  separated : ∀ j, (net.tube j).Separated
  clear : ∀ q, net.Clear q
  inside : net.interior ⊆ W.C
  box : ∀ i, ExitBox g d.p d.action net i (W.N ∩ d.success.disk)
  visit : ∀ i ∈ watch, ∀ q, Station a i q →
    MapsTo (net.site q).embed (square η) (window W i)
  detect : ∀ i ∈ watch, ∀ q, Station a i q →
    net.interior ∩ window W i ⊆ (net.site q).embed '' square η

namespace Boxes
variable {watch : Set Bool} (v : Boxes g W F η a f watch)

theorem ports (ht : g.Tracks d.p) (h : Width b (Parameter.base ^ F.m) η)
    {γ : ℝ → U} {A B : ℝ} (hab : A ≤ B)
    (hγ : ∀ t ∈ Icc A B, HasDerivAt γ (eval g.G (γ t)) t ∧ γ t ∈ W.N)
    (hb : Transport.Ray (d.success.Q (γ B))) : v.net.Ports γ A B :=
  ExitBox.ports ht W.avoids h v.box hγ
    ⟨(hγ B (right_mem_Icc.mpr hab)).2,d.success.ray_mem hb⟩

theorem readout (q : a.Q) {x : Period.Section.E} (hx : x ∈ square η) :
    (v.net.site q).real x = g.codes d.p d.action ((v.net.site q).embed x) := by
  funext i
  rw [Site.real,Function.comp_apply,← (v.box q).aligned x hx,pair_index]

theorem measure {i : Bool} (hi : i ∈ watch) {q : a.Q} (hq : Station a i q)
    {x : Period.Section.E} (hx : x ∈ square η) {j : ℕ}
    (hs : Period.Routing.Chart.Segment.Signal (Parameter.base ^ F.m) η
      ((v.net.site q).real x) j) : sample g W F η ((v.net.site q).embed x) j := by
  rw [v.readout q hx] at hs
  refine ⟨?_,hs⟩
  have hu := v.visit i hi q hq hx
  cases i
  · exact Or.inl hu
  · exact Or.inr hu

theorem at_site {i : Bool} (hi : i ∈ watch) {q : a.Q} (hq : Station a i q)
    {u : U} (hu : u ∈ v.net.interior) (hw : u ∈ window W i) :
    ∃ x ∈ square η, u = (v.net.site q).embed x := by
  obtain ⟨x,hx,he⟩ := v.detect i hi q hq ⟨hu,hw⟩
  exact ⟨x,hx,he.symm⟩

end Boxes

end Stability.Radial.Lift.Chart
