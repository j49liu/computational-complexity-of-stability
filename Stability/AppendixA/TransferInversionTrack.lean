import Stability.AppendixA.TransferInversionVisits

/-! # What an inspection sees before projection

A data track may contain letters of the history alphabet on an
arbitrary input tape. No operation on the data track can cross the
first such letter. The suffix starting there is therefore invariant.
This certifies the precise prefix added at the two inspections. -/
noncomputable section
namespace Stability.Transfer

variable {I A Q H : Type}

/-- The topmost misplaced history letter and everything below it. -/
def fixedPart : List (A ⊕ H) → List (A ⊕ H)
  | [] => []
  | .inl _ :: s => fixedPart s
  | .inr h :: s => .inr h :: s

theorem fixedPart_decomp (x : List (A ⊕ H)) :
    ∃ w : List A, x = w.map Sum.inl ++ fixedPart x := by
  induction x with
  | nil => exact ⟨[],rfl⟩
  | cons a x ih =>
    cases a with
    | inr h => exact ⟨[],rfl⟩
    | inl a =>
      obtain ⟨w,hw⟩ := ih
      exact ⟨a :: w,congrArg (List.cons (Sum.inl a)) hw⟩

theorem fixedPart_append (w : List A) (x : List (A ⊕ H)) :
    fixedPart (w.map Sum.inl ++ x) = fixedPart x := by
  induction w <;> simp_all [fixedPart]

theorem data_append (w : List A) (x : List (A ⊕ H)) :
    (w.map Sum.inl ++ x).filterMap dataLetter = w ++ x.filterMap dataLetter := by
  induction w <;> simp_all [dataLetter]

theorem fixedPart_inj {x y : List (A ⊕ H)} (he : fixedPart x = fixedPart y)
    (hp : x.filterMap dataLetter = y.filterMap dataLetter) : x = y := by
  obtain ⟨u,hu⟩ := fixedPart_decomp x
  obtain ⟨v,hv⟩ := fixedPart_decomp y
  rw [hu,hv,data_append,data_append,he] at hp
  obtain rfl := List.append_cancel_right hp
  rw [hu,hv,he]

variable [DecidableEq I] {g : Logical.Graph Q I A H} {q t : Q}
  {u v : Media I A H} {n : ℕ}

private theorem fixedPut (s : Rows I A H) (a : A) (i j : I) :
    fixedPart (Logical.put s (some j) (.inl a) (some i)) = fixedPart (s (some i)) := by
  by_cases h : i = j
  · subst j; simp [fixedPart]
  simp [Logical.put,h]

theorem Physical.fixed {c : Logical.Cmd I A H} (h : Physical (encode c) u v) (i : I) :
    fixedPart (contents v (some i)) = fixedPart (contents u (some i)) := by
  cases c with
  | idle => rw [show v = u from h]
  | push j a =>
    rw [Writes.contents (show Writes (some j) (.inl a) u v from h)]
    exact fixedPut _ _ _ _
  | pop j a =>
    rw [Writes.contents (show Writes (some j) (.inl a) v u from h)]
    exact (fixedPut _ _ _ _).symm
  | record a =>
    rw [Writes.contents (show Writes none (.inr a) u v from h)]
    simp
  | erase a =>
    rw [Writes.contents (show Writes none (.inr a) v u from h)]
    simp

theorem Run.fixed (h : Run (compile g) n (.base q) u (.base t) v) (i : I) :
    fixedPart (contents v (some i)) = fixedPart (contents u (some i)) := by
  induction n using Nat.strong_induction_on generalizing q u with
  | h n ih =>
    rcases h.invert with ⟨_,rfl,_⟩ | ⟨_,_,_,k,hk,⟨_,_,rfl⟩,hp,hr⟩
    · rfl
    exact (ih k hk hr).trans (hp.fixed i)

/-- A prefix inserted in the projected stack is also inserted, letter by
letter, on top of the original unprojected stack. -/
theorem Run.raw_prefix (h : Run (compile g) n (.base q) u (.base t) v) (i : I) (w : List A)
    (hp : (project (contents v)).1 i = w ++ (project (contents u)).1 i) :
    contents v (some i) = w.map Sum.inl ++ contents u (some i) := by
  apply fixedPart_inj
  · rw [fixedPart_append]
    exact h.fixed i
  rw [data_append]
  exact hp

end Stability.Transfer
