import Stability.Section06.PeriodSegmentDrawing
import Stability.Section06.PeriodSegmentMotionTube
import Stability.Section06.PeriodChartUndo

/-! # Nominal data for the two transverse inversions

At a vertex the response is the fixed affine code. Along a tube it
is the transported code. In each case the derivative of the short
connector is needed only at equal endpoints. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Filter Topology Set Stack Routing.Cross Metric
open Stability.Period.Section (E code Control)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {N : Set U} {e : Move b}
    {K : Set U} {M : Set (U × Form)} {d : Success} {L : Poly}
    {n : Realized d K M L} {p : U → Z} {a : Actions} {X Y : U → ℝ}

open Tube.Motion
variable {V J : Type} {g : Graph V J b}
namespace Drawing
variable (D : Drawing d K N M p a R η g)

structure Prescribed (X Y : U → ℝ) : Prop where
  sites : ∀ i, ∀ z ∈ (D.slice i).time ×ˢ square η,
    (X ((D.slice i).embed z), Y ((D.slice i).embed z)) = respond a z.2
  inverse : ∀ j, ∀ z ∈ (D.tube j).region,
    ContDiffAt ℝ 1 (fun w : Box × ℝ × ℝ => ((D.tube j).response w.1).symm w.2)
      (z,X ((D.tube j).embed z),Y ((D.tube j).embed z))
  values : ∀ j, ∀ z ∈ (D.tube j).time ×ˢ port R η (g.action j),
    (X ((D.tube j).embed z),Y ((D.tube j).embed z)) = (D.tube j).response z z.2

theorem from_words {r q : ℝ} (s : Pull.System r q) (w : J → List Loop)
    (hi : ∀ i, ∀ z ∈ (D.slice i).time ×ˢ square η,
      (X ((D.slice i).embed z),Y ((D.slice i).embed z)) = respond a z.2)
    (hc : ∀ j, (D.tube j).response = columns s (w j))
    (hv : ∀ j, ∀ z ∈ (D.tube j).time ×ˢ port R η (g.action j),
      (X ((D.tube j).embed z),Y ((D.tube j).embed z)) = columns s (w j) z z.2) :
    D.Prescribed X Y where
  sites := hi
  inverse j z _ := by rw [hc]; exact (column_inverse s _).contDiffAt
  values j z hz := by rw [hc]; exact hv j z hz

theorem nominal (hv : D.Prescribed X Y) (hg : Tube.Smooth K p X Y)
    (hc : ∀ x ∈ K, OnCurves (p x)) (hs : ∀ x ∈ K, p x ∈ Surface) :
    D.Nominal X Y := by
  have hu (x) (hx : x ∈ K) := undo_smooth (domain_mem (hc x hx) (hs x hx)) (X x,Y x)
  refine ⟨fun i => ⟨?_,hv.sites i⟩,fun j => (D.tube j).decoder_smooth hg (hv.inverse j) hu,
    hv.values⟩
  intro z hz
  have hm := (D.slice i).image hz
  refine decoder_smooth ((D.slice i).smooth z hz) (hg.map _ hm) ?_ (hu _ hm)
  exact ((readback_smooth a).of_le (m := 1) (by simp)).contDiffAt.comp _
    contDiffAt_snd

end Drawing

end Stability.Period.Routing.Chart.Segment
