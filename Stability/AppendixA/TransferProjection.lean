import Stability.AppendixA.TransferPhysical

/-! # Projection to logical memory, even on malformed tracks

Entries with the wrong tag can be discarded. A completed operation
can remove only a symbol of the correct type at the physical top. -/
noncomputable section
namespace Stability.Transfer
variable {I A H Q : Type} [DecidableEq I]
abbrev Media (I A H : Type) := Tape (Option I) (A ⊕ H)
abbrev Rows (I A H : Type) := Option I → List (A ⊕ H)

def dataLetter : A ⊕ H → Option A
  | .inl a => some a
  | .inr _ => none

def logLetter : A ⊕ H → Option H
  | .inr h => some h
  | .inl _ => none

def project (w : Rows I A H) : Logical.Mem I A H :=
  (fun i => (w (some i)).filterMap dataLetter,(w none).filterMap logLetter)

omit [DecidableEq I] in
theorem project_tracks (x : Logical.Mem I A H) : project (tracks x) = x := by
  have ha (l : List A) : (l.map (Sum.inl (β := H))).filterMap dataLetter = l := by
    induction l <;> simp_all [dataLetter]
  have hh (l : List H) : (l.map (Sum.inr (α := A))).filterMap logLetter = l := by
    induction l <;> simp_all [logLetter]
  simp [project,tracks,ha,hh]

theorem project_push (w : Rows I A H) (i : I) (a : A) :
    project (Logical.put w (some i) (.inl a)) =
      (Logical.put (project w).1 i a,(project w).2) := by
  apply Prod.ext
  · funext j
    by_cases hj : j = i
    · subst j
      simp [project,dataLetter]
    simp [project,hj]
  simp [project]

theorem project_record (w : Rows I A H) (h : H) :
    project (Logical.put w none (.inr h)) = ((project w).1,h :: (project w).2) := by
  simp [project,logLetter]

variable {read : Media I A H → Rows I A H}

def Faithful (read : Media I A H → Rows I A H) :=
  ∀ ⦃i a x y⦄, Writes i a x y → read y = Logical.put (read x) i a

theorem Faithful.acts (h : Faithful read) {x y : Media I A H} {c : Logical.Cmd I A H}
    (hc : Physical (encode c) x y) : Logical.Acts c (project (read x)) (project (read y)) := by
  cases c with
  | idle => exact congrArg (project ∘ read) (show y = x from hc)
  | push i a => exact (congrArg project (h hc)).trans (project_push _ _ _)
  | pop i a => exact (congrArg project (h hc)).trans (project_push _ _ _)
  | record b => exact (congrArg project (h hc)).trans (project_record _ _)
  | erase b => exact (congrArg project (h hc)).trans (project_record _ _)

end Stability.Transfer
