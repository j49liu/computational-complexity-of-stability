import Stability.Section07.IsolatedEven.Face

/-! # The facets of the cross-polytope form a cycle modulo two -/

namespace Stability.EvenLS
noncomputable section

variable {ι : Type}

/-- Sum over exactly one sign choice for each coordinate, in list order. -/
def oct : List ι → Co (Label ι) → Bit
  | [], f => f []
  | i::I, f => oct I (cone (plus i) f) + oct I (cone (i,false) f)

theorem oct_add (I : List ι) (f g : Co (Label ι)) :
    oct I (f+g) = oct I f + oct I g := by
  induction I generalizing f g with
  | nil => rfl
  | cons i I ih =>
    have he (v : Label ι) : cone v (f+g) = cone v f + cone v g := rfl
    rw [oct,he,he,ih,ih,oct,oct]
    ac_rfl

@[simp] theorem oct_zero (I : List ι) : oct I (0 : Co (Label ι)) = 0 := by
  have h := oct_add I (0 : Co (Label ι)) 0
  rw [zero_add,CharTwo.add_self_eq_zero] at h
  exact h

theorem oct_congr {I : List ι} {f g : Co (Label ι)}
    (h : ∀ l, l.map Prod.fst = I → f l = g l) : oct I f = oct I g := by
  induction I generalizing f g with
  | nil => exact h [] rfl
  | cons i I ih =>
    rw [oct,oct]
    exact congrArg₂ (· + ·) (ih fun l hl => h (plus i::l) (by simp [hl,plus]))
      (ih fun l hl => h ((i,false)::l) (by simp [hl]))

theorem oct_pos {I : List ι} {f : Co (Label ι)}
    (h : ∀ l, l.map Prod.fst = I → ∀ j, (j,false) ∈ l → f l = 0) :
    oct I f = f (I.map plus) := by
  induction I generalizing f with
  | nil => rfl
  | cons i I ih =>
    have hz : oct I (cone (i,false) f) = 0 := by
      rw [← oct_zero I]
      exact oct_congr fun l hl => h ((i,false)::l) (by simp [hl]) i (by simp)
    rw [oct,hz,add_zero]
    exact ih (fun l hl j hj => h (plus i::l) (by simp [hl,plus]) j (by simp [hj]))

theorem oct_bd (I : List ι) (f : Co (Label ι)) : oct I (bd f) = 0 := by
  induction I generalizing f with
  | nil => rfl
  | cons i I ih =>
    rw [oct,cone_bd,cone_bd,oct_add,oct_add,ih,ih,add_zero,
        CharTwo.add_self_eq_zero]

theorem oct_flip (I : List ι) (f : Co (Label ι)) : oct I (pull flip f) = oct I f := by
  induction I generalizing f with
  | nil => rfl
  | cons i I ih =>
    rw [oct,oct,show cone (plus i) (pull flip f) = pull flip (cone (i,false) f) from rfl,
      show cone (i,false) (pull flip f) = pull flip (cone (plus i) f) from rfl,
      ih,ih,add_comm]

theorem oct_even {I : List ι} (hne : I ≠ []) {f : Co (Label ι)} (he : pull flip f = f) :
    oct I f = 0 := by
  cases I with
  | nil => contradiction
  | cons i I =>
    have h : cone (i,false) f = pull flip (cone (plus i) f) :=
      congrArg (cone (i,false)) he.symm
    rw [oct,h,oct_flip,CharTwo.add_self_eq_zero]

end
end Stability.EvenLS
