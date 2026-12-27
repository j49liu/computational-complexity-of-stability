import Stability.Section06.PeriodSegmentStamp

/-! Identify an inspection by its incoming edge, including at
the boundaries of a chart trajectory. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)


open Wire Panel

variable {m b j : ℕ} {H : Type} {i : Bool} {p : Circuit m H} {q : p.Q}
  {f : Symbol m H ≃ Stack.Letter b} {l a c : List (WireEdge p)} {e : WireEdge p}

def Station (p : Circuit m H) (i : Bool) (q : p.Q) :=
  q ≠ p.start ∧ ∀ e : WireEdge p, e.dst = q ↔ e.label.2 = some i

theorem station (hi : Located p i) : ∃ q, Station p i q := by
  obtain ⟨u,t,v,he,_,hu⟩ := hi
  have h₀ : t ≠ p.start := fun e => p.first (e ▸ he)
  refine ⟨t,h₀,fun e => ?_⟩
  cases h : e.success with
  | true =>
    obtain rfl := WireEdge.success_iff.mp h
    exact iff_of_false (Ne.symm h₀) (by simp [WireEdge.final,pause])
  | false =>
    have hg := WireEdge.ordinary h
    refine ⟨fun h => ?_,fun k => (hu hg k).2.2⟩
    rw [h] at hg
    rcases p.join he hg with ⟨hl,_⟩|hs
    · rw [← hl]; rfl
    cases hs

theorem Station.occurs (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j) :
    ∃ a e c, l = a ++ e :: c ∧ e.dst = q ∧
      Sentinels ((a ++ [e]).map (wireGraph p f).action) j := by
  obtain ⟨u,v,hw,_,_,ht⟩ := hs
  obtain ⟨a,d,rfl,ha,hd⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨e,c,rfl,he,_⟩ := List.map_eq_cons_iff.mp hd
  refine ⟨a,e,c,rfl,(hq.2 e).mpr (by rw [he]; rfl),?_⟩
  rw [wire_actions,List.map_append,List.map_singleton,ha,he]
  exact ht

private theorem unique_mark {a c x y : Log m H} {d : Panel.Signal m H}
    (h : x ++ pause (some i) :: y = a ++ d :: c)
    (hx : Skips i x) (hy : Skips i y) (hd : d.2 = some i) :
    x = a ∧ d = pause (some i) := by
  rcases List.append_eq_append_iff.mp h with ⟨l,rfl,he⟩ | ⟨l,rfl,he⟩
  · cases l with
    | nil => exact ⟨by simp,(List.cons.inj he).1.symm⟩
    | cons z l =>
      rw [List.cons_append] at he
      rw [(List.cons.inj he).2] at hy
      exact (hy d (by simp) hd).elim
  · cases l with
    | nil => exact ⟨by simp,(List.cons.inj he).1⟩
    | cons z l =>
      rw [List.cons_append] at he
      exact (hx z (by simp) ((List.cons.inj he).1 ▸ hd)).elim

theorem Station.reads (hq : Station p i q) (hs : Stamp f (l.map WireEdge.label) i j)
    (hl : l = a ++ e :: c) (he : e.dst = q) :
    Sentinels ((a ++ [e]).map (wireGraph p f).action) j := by
  obtain ⟨x,y,hw,hx,hy,ht⟩ := hs
  rw [hl,List.map_append,List.map_cons] at hw
  obtain ⟨rfl,hd⟩ := unique_mark hw.symm hx hy ((hq.2 e).mp he)
  rw [wire_actions,List.map_append,List.map_singleton,hd]
  exact ht


end Stability.Period.Routing.Chart.Segment

