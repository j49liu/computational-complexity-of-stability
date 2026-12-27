import Stability.Section06.PeriodSegmentSight
import Stability.AppendixA.CountdownMidpointPath

/-! The first complete epoch of any nonempty segment between
midpoints fixes the bound on all further extensions. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


variable {d : Devices} {b j : ℕ} {f : Symbol d.m d.H ≃ Stack.Letter b}
  {l : List (WireEdge (graph d))} {R η A B D : ℝ} {N : Set U} {G : U → U}
  {n : Network N G R η (wireGraph (graph d) f)} {γ : ℝ → U} {x y : E}
  {q : (graph d).Q}

theorem first_success (hc : 0 < l.countP WireEdge.success) :
    ∃ a c, l = (a ++ [WireEdge.final (graph d)]) ++ c ∧ WireEdge.Unmarked a := by
  induction l with
  | nil => simp at hc
  | cons e l ih =>
    cases h : e.success with
    | true =>
      obtain rfl := WireEdge.success_iff.mp h
      exact ⟨[],l,rfl,by simp [WireEdge.Unmarked]⟩
    | false =>
      obtain ⟨a,c,rfl,ha⟩ := ih (by simpa [h] using hc)
      exact ⟨e::a,c,rfl,List.forall_mem_cons.mpr ⟨h,ha⟩⟩

theorem Network.Path.countdown
    (hp : n.Path γ A (graph d).start x l D (graph d).start y) (h : Width b R η)
    (hf : Numbered f) (hq : Station (graph d) false q)
    (hc : 0 < l.countP WireEdge.success) :
    ∃ (w : Log d.m d.H) (u v : Sheet d.m d.H) (g : Header), w ∈ logs l ∧ Record d u w v g ∧
      l.countP WireEdge.success ≤ g.2.1 ∧ Rates.Universal.U g.1 (g.2.1-1) ∧
      ∃ a ∈ Ioo A D, ∃ z ∈ square η, γ a = (n.site q).embed z ∧
        Signal R η ((n.site q).real z) g.1 := by
  obtain ⟨a,c,rfl,ha⟩ := first_success hc
  obtain ⟨T,k,z,ht,hc'⟩ := hp.cut h
  have hk : k = (graph d).start := ht.last_dst h
  subst k
  obtain ⟨g,hg⟩ := Countdown.Midpoint.forward (wire_epoch (ht.run h) ha)
  have hm : a.map WireEdge.label ∈ logs ((a ++ [WireEdge.final (graph d)]) ++ c) := by
    rw [logs_epoch ha]
    exact List.mem_cons_self
  have hle := (hg.extends (of_path (hp.run h)) hm rfl).1
  rw [logs_length] at hle
  refine ⟨_,_,_,_,hm,hg,hle,hg.member,?_⟩
  have hs : Stamp f ((a ++ [WireEdge.final (graph d)]).map WireEdge.label) false g.1 := by
    rw [List.map_append,List.map_singleton]
    exact stamp (a := []) (z := [Wire.pause none]) hf hg.shown
      (by simp [Skips]) (by simp [Skips,Wire.pause])
  obtain ⟨t,ht',he⟩ := ht.display h hq hs
  exact ⟨t,⟨ht'.1,ht'.2.trans_le hc'.finish.2.2⟩,he⟩


end Stability.Period.Routing.Chart.Segment
