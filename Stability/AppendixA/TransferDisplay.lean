import Stability.AppendixA.TransferScan

/-! # Display of a prepared tagged word

The forward sweep crosses the right marker. The backward sweep stops
at the tag, removes it, then idles into the inspection state. -/
namespace Stability.Transfer.Display
open Stream' (cons)

inductive Phase
  | start | forward | turn | backward | clear | inspect
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.start,.forward,.turn,.backward,.clear,.inspect},by intro x; cases x <;> simp⟩

variable {I A : Type}

inductive Edge (raw : Col I A → Prop) (tag : Col I A → Col I A) :
    Phase → Move I A → Phase → Prop
  | start : Edge raw tag .start (.cross true .left .left) .forward
  | go (c) : Edge raw tag .forward (.cross true (.col c) (.col c)) .forward
  | endmark : Edge raw tag .forward (.cross true .right .right) .turn
  | turn : Edge raw tag .turn (.cross false .right .right) .backward
  | back {c} : raw c → Edge raw tag .backward (.cross false (.col c) (.col c)) .backward
  | clear {c} : raw c → Edge raw tag .backward (.cross false (.col (tag c)) (.col c)) .clear
  | inspect : Edge raw tag .clear .idle .inspect

variable {raw : Col I A → Prop} {tag : Col I A → Col I A}

inductive Walk (raw : Col I A → Prop) (tag : Col I A → Col I A) :
    ℕ → Phase → Tape I A → Phase → Tape I A → Prop
  | nil {q x} : Walk raw tag 0 q x q x
  | cons {q c r x y n s z} (e : Edge raw tag q c r) (h : Acts c x y)
      (p : Walk raw tag n r y s z) : Walk raw tag (n+1) q x s z

theorem append {n q x r y m s z} (h : Walk raw tag n q x r y) (k : Walk raw tag m r y s z) :
    Walk raw tag (m+n) q x s z := by
  induction h with
  | nil => exact k
  | cons e h _ ih => exact .cons e h (ih k)

theorem go (xs : List (Col I A)) (l r : Word I A) :
    Walk raw tag xs.length .forward (l,front xs r) .forward (front xs.reverse l,r) := by
  induction xs generalizing l with
  | nil => exact .nil
  | cons c xs ih =>
    rw [List.reverse_cons,front_append,List.length_cons]
    exact .cons (.go c) .right (ih (cons (.col c) l))

theorem back (xs : List (Col I A)) (hx : ∀ c ∈ xs, raw c) (l r : Word I A) :
    Walk raw tag xs.length .backward (front xs l,r) .backward (l,front xs.reverse r) := by
  induction xs generalizing r with
  | nil => exact .nil
  | cons c xs ih =>
    rw [List.reverse_cons,front_append,List.length_cons]
    exact .cons (.back (hx c (by simp))) .left
      (ih (fun d hd => hx d (by simp [hd])) (cons (.col c) r))

theorem display (P X : List (Col I A)) {c : Col I A} (hc : raw c)
    (hx : ∀ d ∈ X, raw d) (l r : Word I A) :
    Walk raw tag (P.length+2*X.length+6) .start (frame (P ++ tag c :: X) l r)
      .inspect (front P.reverse (cons .left l),front (c :: X) (cons .right r)) := by
  let L := front P.reverse (cons .left l)
  let R := cons Letter.right r
  have h₁ := go (raw := raw) (tag := tag) (P ++ tag c :: X) (cons .left l) R
  simp only [List.reverse_append,List.reverse_cons,front_append,front,
    List.length_append,List.length_cons] at h₁
  have h₂ := back (raw := raw) (tag := tag) X.reverse
    (fun d hd => hx d (List.mem_reverse.mp hd)) (cons (.col (tag c)) L) R
  rw [List.reverse_reverse,List.length_reverse] at h₂
  have h₃ : Walk raw tag 2 .backward (cons (.col (tag c)) L,front X R)
      .inspect (L,front (c :: X) R) := .cons (.clear hc) .left (.cons .inspect .idle .nil)
  rw [show P.length+2*X.length+6 = (2+X.length+1+1+(P.length+(X.length+1)))+1 by omega]
  simp only [frame,front_append,front]
  exact .cons .start .right (append h₁ (.cons .endmark .right
    (.cons .turn .left (append h₂ h₃))))

/-- The common word can be empty, in which case the right sentinel
itself carries the tag. -/
theorem common (U D : List (Col I A)) (s t b : Col I A)
    (h : ∀ c ∈ U ++ t :: D, raw c) (l r : Word I A) :
    ∃ W k, k ≤ 3*(U.length + D.length)+8 ∧
      Walk raw tag k .start (frame (b :: s :: (U.reverse ++ W)) l r)
        .inspect (front U (cons (.col s) (cons (.col b) (cons .left l))),
          front U (cons (.col t) (front D (cons .right r)))) := by
  have hn : U ++ t :: D ≠ [] := by simp
  generalize he : U ++ t :: D = Y at h hn
  cases Y with
  | nil => exact (hn rfl).elim
  | cons c X =>
    have hl := congrArg List.length he
    simp only [List.length_append,List.length_cons] at hl
    have hd := display (tag := tag) (b :: s :: U.reverse) X (h c (by simp))
      (fun d hd => h d (by simp [hd])) l r
    refine ⟨tag c :: X,(b :: s :: U.reverse).length+2*X.length+6,?_,?_⟩
    · simp; omega
    rw [← he] at hd
    simpa only [List.cons_append,List.reverse_cons,List.reverse_reverse,front_append,
      front] using hd

end Stability.Transfer.Display
