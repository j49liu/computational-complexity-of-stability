import Stability.AppendixA.UnaryPhases

/-! Prepare a physical display by putting two copies of the unary word
on top of the original header. The two loop entrances write bottom
letters, which distinguish them from the loop returns. -/
namespace Stability.Panel
open Logical Unary


open Slot Cmd
abbrev Port (m : ℕ) := Slot (Fin (m+1))
abbrev Bit := Option Unit
def tick : Bit := some ()

inductive State
  | init | mark | first | put | stash | middle | second | copy | bottom | done
  deriving DecidableEq

instance : Fintype State :=
  ⟨{.init,.mark,.first,.put,.stash,.middle,.second,.copy,.bottom,.done},
    by intro i; cases i <;> simp⟩

variable {m : ℕ} {H : Type}

inductive Edge : Graph State (Port m) Bit H
  | left : Edge .init (push (bank false 0) none) .mark
  | mark : Edge .mark (push temp none) .first
  | read : Edge .first (pop (bank true 0) tick) .put
  | put : Edge .put (push (bank false 0) tick) .stash
  | stash : Edge .stash (push temp tick) .first
  | turn : Edge .first (pop (bank true 0) none) .middle
  | tag : Edge .middle (push (bank false 0) none) .second
  | take : Edge .second (pop temp tick) .copy
  | copy : Edge .copy (push (bank false 0) tick) .second
  | clear : Edge .second (pop temp none) .bottom
  | base : Edge .bottom (push (bank true 0) none) .done

theorem branch : Local (Edge (m := m) (H := H)) := by
  intro q c r d s h k
  cases h <;> cases k <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.data _ (by simp [tick]))

theorem merge : Local (Rev (Edge (m := m) (H := H))) := by
  intro q c r d s h k
  unfold Rev at h k
  generalize hc : back c = c' at h
  generalize hd : back d = d' at k
  replace hc := congrArg back hc
  replace hd := congrArg back hd
  simp only [back_back] at hc hd
  subst c; subst d
  cases h <;> cases k <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.data _ (by simp [tick]))

def prepare (m : ℕ) (H : Type) : Device m State H where
  edge := Edge
  start := .init
  stop := .done
  first := by intro q c h; cases h
  last := by intro c q h; cases h
  branch := branch
  merge := merge


end Stability.Panel
