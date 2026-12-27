import Stability.Section06.PeriodBoxExit
import Stability.Section06.PeriodSegmentMargin
import Stability.Section06.PeriodChartClosedArc

/-! # Port selection on arbitrary solution segments

Only the reference map is constant in the box. The polynomial map
may vary. The short connector recovers the same pair at the middle
section and at the first exit. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Routing.Cross
open Stability.Period.Section (E code)
variable {V J : Type} {b : ℕ} {R η : ℝ} {N : Set U}
  {g : Graph V J b} {i : V} {γ : ℝ → U} {A B : ℝ}
  {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
  {n : Realized d K T L} {r : U → Z} {w : Actions}
  {p : Network N (eval n.G) R η g} {target : Set U}

structure ExitBox (n : Realized d K T L) (r : U → Z) (w : Actions)
    (p : Network N (eval n.G) R η g) (i : V) (target : Set U) where
  region : Set U
  height : U → ℝ
  transverse : U → E
  vertex : Z
  opened : IsOpen region
  middle : ∀ x ∈ square η, (p.site i).embed x ∈ region ∧
    height ((p.site i).embed x) = 0
  aligned : ∀ x ∈ square η, pair (n.codes r w ((p.site i).embed x)) = code (p.site i).err 0 x
  ends : ∀ z ∈ closure region ∩ target, height z ≤ 0
  forward : ∀ z ∈ closure region ∩ N, DifferentiableAt ℝ height z ∧
    (z,fderiv ℝ height z) ∈ T
  reference : closure region ∩ N ⊆ Constant r vertex K
  accuracy : ∀ z ∈ frontier region ∩ N, 0 < height z →
    dist (pair (n.codes r w z)) (transverse z) ≤ radius R η
  boundary : ∀ z ∈ frontier region ∩ N, 0 < height z →
    ∃ j, g.src j = i ∧ transverse z ∈ port R (2*η/5) (g.action j)

namespace ExitBox
variable (ht : n.Tracks r) (hz : ∀ z ∈ N, d.Q z ≠ 0) (h : Width b R η)
include ht hz h

theorem selects (v : ExitBox n r w p i target) (hab : A < B)
    (hγ : ∀ t ∈ Icc A B, HasDerivAt γ (eval n.G (γ t)) t ∧ γ t ∈ N)
    {x : E} (hx : x ∈ square η) (ha : γ A = (p.site i).embed x)
    (hb : γ B ∈ target) : ∃ j, g.src j = i ∧ (p.tube j).Admits x := by
  obtain ⟨hm,h₀⟩ := v.middle x hx
  rw [← ha] at hm h₀
  have hc : ContinuousOn γ (Icc A B) :=
    fun t ht => (hγ t ht).1.continuousAt.continuousWithinAt
  have hn : MapsTo γ (Icc A B) N := fun t ht => (hγ t ht).2
  obtain ⟨t,hh,hin,hex,hpos⟩ := box_first_exit (c := fun _ => (0:ℝ)) hab hc hn
    v.opened hm h₀ (fun z => v.ends _ ⟨z,hb⟩)
    (fun t ht hu => by
      obtain ⟨hd,hp⟩ := v.forward _ ⟨hu,hn ht⟩
      exact ⟨_,(n.active _ hp (hz _ (hn ht))).1,hd.hasFDerivAt.comp_hasDerivAt t (hγ t ht).1⟩)
    (fun s _ _ => hasDerivAt_const s (0:ℝ))
  have hp := (hpos t ⟨hh.1,le_rfl⟩).1
  have hs : Icc A t ⊆ Icc A B := Icc_subset_Icc le_rfl hh.2
  have hv : MapsTo γ (Icc A t) (Constant r v.vertex K) := by
    intro s h'
    refine v.reference ⟨?_,hn (hs h')⟩
    rcases h'.2.eq_or_lt with rfl|hl
    · exact frontier_subset_closure hex.1
    exact subset_closure (hin ⟨h'.1,hl⟩)
  have he := ht.constant_on_segment hh.1.le (fun s h' => (hγ s (hs h')).1) hv w
  obtain ⟨j,hj,hy⟩ := v.boundary _ hex hp
  have hd := v.accuracy _ hex hp
  subst i
  rw [← he,ha,v.aligned x hx] at hd
  exact ⟨j,rfl,(p.tube j).admits_of_exit h hx hy hd⟩

theorem ports (v : ∀ i, ExitBox n r w p i target)
    (hγ : ∀ t ∈ Icc A B, HasDerivAt γ (eval n.G (γ t)) t ∧ γ t ∈ N)
    (hb : γ B ∈ target) : p.Ports γ A B := by
  intro a ha i x hx he
  exact (v i).selects ht hz h ha.2 (fun t ht => hγ t (Icc_subset_Icc ha.1 le_rfl ht)) hx he hb

end ExitBox

end Stability.Period.Routing.Chart.Segment
