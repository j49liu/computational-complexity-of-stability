import Stability.AppendixA.WireVisit

/-! Preserve isolated inspection vertices when assembling a program. -/
namespace Stability.Wire
open Transfer


variable {I A : Type} {p q : Block I A} {i j : Bool}

theorem Located.seq (h : Located p i) (k : Avoids q i) : Located (p.seq q none) i := by
  obtain ⟨s,t,r,e,a,he⟩ := h
  refine ⟨Sum.inl s,Sum.inl t,Sum.inl r,Chain.left e,Chain.left a,?_⟩
  intro u c v f hf
  cases f with
  | left g =>
    obtain ⟨rfl,rfl,rfl⟩ := he g hf
    exact ⟨rfl,rfl,rfl⟩
  | right g => exact (k g hf).elim
  | bridge => cases hf

theorem Avoids.located (h : Avoids p i) (k : Located q i) : Located (p.seq q none) i := by
  obtain ⟨s,t,r,e,a,he⟩ := k
  refine ⟨Sum.inr s,Sum.inr t,Sum.inr r,Chain.right e,Chain.right a,?_⟩
  intro u c v f hf
  cases f with
  | left g => exact (h g hf).elim
  | right g =>
    obtain ⟨rfl,rfl,rfl⟩ := he g hf
    exact ⟨rfl,rfl,rfl⟩
  | bridge => cases hf

private theorem no_idle {c : Move I A} (h : Separate c .idle) : False := by cases h

theorem Located.private_idle (h : Located p i) :
    ∃ t, t ≠ p.start ∧ t ≠ p.stop ∧
      (∃ s, ∀ u c, p.edge u c t ↔ u = s ∧ c = pause (some i)) ∧
      (∃ r, ∀ c v, p.edge t c v ↔ c = pause none ∧ v = r) := by
  obtain ⟨s,t,r,he,ha,_⟩ := h
  refine ⟨t,fun h => p.first (h ▸ he),fun h => p.last (h ▸ ha),⟨s,?_⟩,⟨r,?_⟩⟩
  · intro u c
    constructor
    · intro g
      rcases p.join g he with h|h
      · exact h.symm
      exact (no_idle h).elim
    rintro ⟨rfl,rfl⟩
    exact he
  intro c v
  constructor
  · intro g
    rcases p.split g ha with h|h
    · exact h
    exact (no_idle h).elim
  rintro ⟨rfl,rfl⟩
  exact ha


end Stability.Wire
