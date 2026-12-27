import Stability.Section06.PeriodSegmentStation
import Stability.Section06.PeriodSegmentVisits
import Stability.Section06.PeriodSegmentReturn

/-! A marked site is visited on both kinds of execution. Every
visit to that site on a lifted trace has the specified readout. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)


open Panel
variable {m b j : ℕ} {H : Type} {i : Bool} {p : Circuit m H} {q : p.Q}
  {f : Symbol m H ≃ Stack.Letter b} {l : List (WireEdge p)}
  {R η A B D d : ℝ} {N : Set U} {G : U → U} {γ : ℝ → U}
  {n : Network N G R η (wireGraph p f)} {x y : E}
  {h : Width b R η} {u w : Bool → Word b}

theorem Network.Path.display (hp : n.Path γ A p.start x l D p.start y)
    (h : Width b R η) (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j) :
    ∃ t ∈ Ioo A D, ∃ z ∈ square η, γ t = (n.site q).embed z ∧
      Signal R η ((n.site q).real z) j := by
  obtain ⟨a,e,c,rfl,rfl,he⟩ := hq.occurs hs
  rw [List.append_cons] at hp
  obtain ⟨t,r,z,ht,hc⟩ := hp.cut h
  obtain rfl : r = e.dst := ht.last_dst h
  have hn : c ≠ [] := by
    intro hm
    subst c
    exact hq.1 ((hc.run h).empty.1)
  obtain ⟨ha,hz,_⟩ := ht.finish
  exact ⟨t,⟨ht.positive (List.concat_ne_nil _ _),hc.positive hn⟩,z,hz,ha,ht.sentinels h he⟩

theorem Network.Trace.display (t : n.Trace h B γ D p.start u l p.start w)
    (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j) :
    ∃ d ∈ Ioo 0 D, ∃ z ∈ square η, γ d = (n.site q).embed z ∧ Signal R η ((n.site q).real z) j := by
  obtain ⟨a,e,c,hl,rfl,he⟩ := hq.occurs hs
  obtain ⟨d,hd,v,hv,ha,hc,hlt⟩ := t.visits hl
  have hn : c ≠ [] := by
    rintro rfl
    exact hq.1 hc.empty.1
  refine ⟨d,⟨hd.1,hlt hn⟩,_,((n.site e.dst).recover v h).choose_spec.1,hv,?_⟩
  change Signal R η ((n.site e.dst).real ((n.site e.dst).point h v)) j
  rw [Site.real_point]
  exact ha.signal h he

theorem Network.Trace.every (t : n.Trace h B γ D p.start u l p.start w)
    (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j)
    (hd : n.Distinct) (hc : n.Clear q) (ht : d ∈ Icc 0 D) (hx : x ∈ square η)
    (he : γ d = (n.site q).embed x) : Signal R η ((n.site q).real x) j := by
  obtain ⟨a,c,v,hl,hv,ha,_⟩ := t.prefix hd hc ht hx he
  have hpt : x = (n.site q).point h v :=
    (hd _ q _ hx _ ((n.site q).recover v h).choose_spec.1 (he.symm.trans hv)).2
  rw [hpt,Site.real_point]
  rcases List.eq_nil_or_concat a with rfl | ⟨a',e,heq⟩
  · exact (hq.1 ha.empty.1.symm).elim
  rw [List.concat_eq_append] at heq
  subst a
  obtain ⟨_,_,_,he'⟩ := ha.cut
  exact ha.signal h (hq.reads (c := c) hs (by simpa using hl) he'.single.2.1.symm)


end Stability.Period.Routing.Chart.Segment
