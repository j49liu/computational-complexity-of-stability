import Stability.AppendixA.WireLocation

/-! Close the control graph with exactly one idle success edge.
The trace of a complete epoch omits that final idle edge. -/
namespace Stability.Wire
open Transfer


variable {I A : Type}

inductive Edge (p : Block I A) : p.Q → Label I A → Bool → p.Q → Prop
  | act {q c r} : p.edge q c r → Edge p q c false r
  | success : Edge p p.stop (pause none) true p.start

variable {p : Block I A} {s t u : p.Q} {a b : Label I A} {i j : Bool}

theorem Edge.endpoints (h : Edge p s a true t) :
    s = p.stop ∧ a = pause none ∧ t = p.start := by cases h; exact ⟨rfl,rfl,rfl⟩

theorem Edge.split (h : Edge p s a i t) (k : Edge p s b j u) :
    (a = b ∧ i = j ∧ t = u) ∨ Separate a.1 b.1 := by
  cases h <;> cases k
  · rename_i h k
    rcases p.split h k with ⟨rfl,rfl⟩|e
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr e
  · exact (p.last ‹_›).elim
  · exact (p.last ‹_›).elim
  exact .inl ⟨rfl,rfl,rfl⟩

theorem Edge.join (h : Edge p t a i s) (k : Edge p u b j s) :
    (a = b ∧ i = j ∧ t = u) ∨ Separate (reverse a.1) (reverse b.1) := by
  cases h <;> cases k
  · rename_i h k
    rcases p.join h k with ⟨rfl,rfl⟩|e
    · exact .inl ⟨rfl,rfl,rfl⟩
    exact .inr e
  · exact (p.first ‹_›).elim
  · exact (p.first ‹_›).elim
  exact .inl ⟨rfl,rfl,rfl⟩

theorem Edge.unmarked : Edge p s a false t ↔ p.edge s a t := by
  constructor
  · intro h; cases h; assumption
  exact Edge.act

theorem Located.closed (h : Located p i) :
    ∃ v, (∃ s, ∀ u c b, Edge p u c b v ↔ u = s ∧ c = pause (some i) ∧ b = false) ∧
      (∃ t, ∀ c b u, Edge p v c b u ↔ c = pause none ∧ b = false ∧ u = t) := by
  obtain ⟨v,hv,hv',⟨s,hs⟩,t,ht⟩ := h.private_idle
  refine ⟨v,⟨s,?_⟩,t,?_⟩
  · intro u c b
    cases b
    · simp [Edge.unmarked,hs]
    exact iff_of_false (fun he => hv he.endpoints.2.2) (by simp)
  intro c b u
  cases b
  · simp [Edge.unmarked,ht]
  exact iff_of_false (fun he => hv' he.endpoints.1) (by simp)

def Ordinary (p : Block I A) : Graph p.Q I A := fun s c t => Edge p s c false t

@[simp] theorem ordinary (p : Block I A) : Ordinary p = p.edge := by
  funext s c t
  exact propext Edge.unmarked

def Epoch (p : Block I A) (x : Tape I A) (w : Trace I A) (y : Tape I A) :=
  ∃ s c z, Path (Ordinary p) p.start x w s z ∧ Edge p s c true p.start ∧ Acts c.1 z y

theorem epoch_iff {x y : Tape I A} {w : Trace I A} : Epoch p x w y ↔ p.Exec x w y := by
  simp only [Epoch,ordinary]
  constructor
  · rintro ⟨s,c,z,h,e,k⟩
    cases e
    cases k
    exact h
  exact fun h => ⟨_,_,_,h,.success,.idle⟩


end Stability.Wire

