import Stability.AppendixA.TransferGraph

/-! # Branch and merge conditions at all physical states -/
namespace Stability.Transfer
variable {Q I A : Type} [DecidableEq I]
  {g : Graph Q I A} {q r s : State Q I} {m n : Move I A}

theorem insert_inj {c d : Col I A} {i : I} {a b : A}
    (hc : c i = none) (hd : d i = none) (he : insert c i a = insert d i b) :
    a = b ∧ c = d := by
  have hab : a = b := by simpa [insert] using congrFun he i
  refine ⟨hab,funext fun j => ?_⟩
  by_cases hj : j = i
  · subst j; exact hc.trans hd.symm
  simpa [insert,hj] using congrFun he j

omit [DecidableEq I] in
private theorem same {x y : Col I A} {b : Bool} {r : State Q I} :
    (Move.cross b (.col x) (.col x) = Move.cross b (.col y) (.col y) ∧ r = r) ∨
    Separate (.cross b (.col x) (.col x)) (.cross b (.col y) (.col y)) := by
  by_cases h : x = y
  · subst y; exact .inl ⟨rfl,rfl⟩
  exact .inr (.read (fun e => h (Letter.col.inj e)))

theorem branch (hg : Branch g) (h : Edge g q m r) (k : Edge g q n s) :
    (m = n ∧ r = s) ∨ Separate m n := by
  cases h <;> cases k <;> try exact same
  · rename_i e _ f
    rcases hg e f with ⟨_,rfl⟩ | he
    · exact .inl ⟨rfl,rfl⟩
    cases he
  · rename_i e _ _ _ _ f
    rcases hg e f with ⟨h,_⟩ | h <;> cases h
  · rename_i _ _ _ _ e _ f
    rcases hg e f with ⟨h,_⟩ | h <;> cases h
  · rename_i _ _ _ _ e _ _ _ _ f
    rcases hg e f with ⟨h,_⟩ | h <;> cases h <;> exact .inl ⟨rfl,rfl⟩
  · exact .inr (.read (by intro he; cases Letter.col.inj he; contradiction))
  · exact .inr (.read (by intro he; cases Letter.col.inj he; contradiction))
  · exact .inr (.read (by intro he; cases Letter.col.inj he; contradiction))
  · exact .inr (.read (by intro he; cases Letter.col.inj he; contradiction))
  · rename_i i a r c e he b t d hf f
    rcases hg e f with ⟨he,rfl⟩ | he
    · cases he
      by_cases hc : c = d
      · exact .inl ⟨by rw [hc],rfl⟩
      exact .inr (.read (fun h => hc (Letter.col.inj h)))
    cases he
  · rename_i i a r c e he b t d hf f
    by_cases hc : insert c i a = insert d i b
    · obtain ⟨rfl,rfl⟩ := insert_inj he hf hc
      rcases hg e f with ⟨_,rfl⟩ | h
      · exact .inl ⟨rfl,rfl⟩
      cases h with
      | pop _ hn => exact (hn rfl).elim
    exact .inr (.read (fun h => hc (Letter.col.inj h)))
  · exact .inr (.read (by simp))
  · exact .inr (.read (by simp))
  · exact .inl ⟨rfl,rfl⟩

theorem merge (hg : Branch (converse g)) (h : Edge g r m q) (k : Edge g s n q) :
    (m = n ∧ r = s) ∨ Separate (reverse m) (reverse n) := by
  rcases branch hg h.backward k.backward with ⟨he,hq⟩|hn
  · exact .inl ⟨by simpa using congrArg reverse he,by simpa using congrArg reflect hq⟩
  exact .inr hn

end Stability.Transfer
