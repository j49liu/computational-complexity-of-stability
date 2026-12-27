import Stability.Section06.PeriodSegmentInspection
import Stability.Section06.PeriodSegmentWirePorts

/-! # First return to the entry section

The only edge entering the start vertex is the idle success.
An earlier success in the list would place a visit to the start
section strictly between the prescribed endpoint times. -/
namespace Stability.Period.Routing.Chart.Segment
open Set Routing.Cross
open Stability.Period.Section (E)

variable {V J : Type} {b : ℕ} {R η A B : ℝ} {g : Graph V J b} {G : U → U}
  {N : Set U} {n : Network N G R η g} {γ : ℝ → U} {i k : V} {x y : E}

theorem Passage.Crosses.positive {e : Stack.Move b} {s t : Site N R η} {p : Passage G e s t}
    (hc : p.Crosses γ A B x y) : A < B := by
  obtain ⟨hle,u,h₀,h₁,_⟩ := hc
  refine hle.lt_of_ne ?_
  rintro rfl
  rw [h₀] at h₁
  exact zero_ne_one h₁

namespace Network.Path

theorem positive {l : List J} (hp : n.Path γ A i x l B k y) (hl : l ≠ []) : A < B := by
  cases hp with
  | nil => exact (hl rfl).elim
  | cons hc ht => exact hc.positive.trans_le ht.finish.2.2

theorem nil_time (hp : n.Path γ A i x [] B k y) : A = B := by cases hp; rfl

theorem last_dst {l : List J} {j : J} (hp : n.Path γ A i x (l ++ [j]) B k y)
    (h : Width b R η) : k = g.dst j := by
  obtain ⟨_,_,_,hs⟩ := (hp.run h).cut
  exact hs.single.2.1

theorem first_return {I C : Type} {p : Wire.Block I C} {f : Transfer.Letter I C ≃ Stack.Letter b}
    {n : Network N G R η (wireGraph p f)} {l : List (WireEdge p)}
    (hp : n.Path γ A p.start x l B p.start y) (h : Width b R η) (hlt : A < B)
    (hi : ∀ z ∈ Ioo A B, ∀ u ∈ square η, γ z ≠ (n.site p.start).embed u) :
    ∃ m, l = m ++ [WireEdge.final p] ∧ WireEdge.Unmarked m ∧
      Wire.Epoch p (Transfer.decodeTape f ((n.site p.start).read b x))
        (m.map WireEdge.label) (Transfer.decodeTape f ((n.site p.start).read b y)) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨m,j,he⟩
  · exact (hlt.ne hp.nil_time).elim
  rw [List.concat_eq_append] at he
  subst l
  have hj : j = WireEdge.final p := by
    apply WireEdge.success_iff.mp
    cases hb : j.success with
    | true => rfl
    | false =>
      have hd : p.start = j.dst := hp.last_dst h
      have ho := WireEdge.ordinary hb
      rw [← hd] at ho
      exact (p.first ho).elim
  subst j
  have hu : WireEdge.Unmarked m := by
    apply WireEdge.unmarked_iff.mpr
    intro hm
    obtain ⟨s,t,rfl⟩ := List.append_of_mem hm
    rw [List.append_cons s (WireEdge.final p) t,List.append_assoc (s ++ [WireEdge.final p]) t] at hp
    obtain ⟨c,v,z,h₁,h₂⟩ := hp.cut h
    have hv : v = p.start := h₁.last_dst h
    subst v
    obtain ⟨hz,hm,_⟩ := h₁.finish
    exact hi c ⟨h₁.positive (List.concat_ne_nil _ _),h₂.positive (List.concat_ne_nil _ _)⟩ z hm hz
  exact ⟨m,rfl,hu,wire_epoch (hp.run h) hu⟩

end Network.Path
end Stability.Period.Routing.Chart.Segment
