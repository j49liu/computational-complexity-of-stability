import Stability.AppendixA.TapeWords
import Stability.AppendixA.TapeSimulation

/-! # Lemma A.2 for deterministic algorithms with work tapes

Compile the two machines independently. Only successful forward
runs must certify membership in the domain. Neither machine has to
clean its work tapes. The final reversible block cleans all of them. -/
namespace Stability.Logical.TapeMachine

variable {I T Q R A : Type} [DecidableEq I] [DecidableEq T]
  [Fintype I] [Fintype T] [Fintype A] [Fintype Q] [Fintype R]

theorem Machine.compiled (M : Machine Q I T A) (o : List I) (hall : ∀ i, i ∈ o) :
    M.Compiled o := by
  obtain ⟨S,hS,c,hc,hd⟩ := StackMachine.compile (table M) (TapeMachine.start M)
  refine ⟨S,hS,c,?_,?_⟩
  · intro x y n h
    obtain ⟨z,hz,rfl⟩ := (computes_iff M x y n).mp h
    refine ⟨(word ∘ z,[]),?_,?_⟩
    · rw [word_data o hall]
      exact hc n _ z hz
    · intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      rfl
  intro x k y h
  rw [word_data o hall] at h
  obtain ⟨n,z,hs,_⟩ := hd k _ y h
  exact ⟨_,n,(computes_iff M x _ n).mpr ⟨z,hs,rfl⟩⟩

theorem lemma_A_2 (f : Machine Q I T A) (g : Machine R I T A)
    (o : List I) (ho : o.Nodup) (hall : ∀ i, i ∈ o)
    (F : (I → List A) → (I → List A) → Prop)
    (success : ∀ x y, F x y → ∃ n m, f.Computes x y n ∧ g.Computes y x m)
    (domain : ∀ x z n, f.Computes x z n → ∃ y, F x y) :
    ∃ (S H : Type) (_ : Fintype S) (_ : Fintype H)
      (c : Block S (Slot (J I T)) (Option A) H),
      (∀ x, (∃ k z, c.Executes k (initial (ports T o) (extend T x)) z) ↔ ∃ y, F x y) ∧
      ∀ x y, F x y → ∃ n m, f.Computes x y n ∧ g.Computes y x m ∧
        (∀ k z, c.Executes k (initial (ports T o) (extend T x)) z ↔
          k = 12*(n+m) + 5*size o x + 15*size o y + 20*o.length + 23 ∧
          z = initial (ports T o) (extend T y)) ∧
        (∀ k q z, Run c.edge k c.start (initial (ports T o) (extend T x)) q z →
          cells z ≤ 12*(n+m) + 6*size o x + 15*size o y + 20*o.length +
            2*Fintype.card (J I T) + 23) :=
  words_of_compiled f g o ho hall (f.compiled o hall) (g.compiled o hall) F success domain

end Stability.Logical.TapeMachine
