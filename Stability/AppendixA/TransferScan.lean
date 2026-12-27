import Stability.AppendixA.TransferRun

/-! # Access to a track by a reversible scan -/
namespace Stability.Transfer
open Stream' (cons)
variable {Q I A : Type}

def front : List (Col I A) → Word I A → Word I A
  | [], r => r
  | c :: cs, r => cons (.col c) (front cs r)

theorem front_append (xs ys : List (Col I A)) (r : Word I A) :
    front (xs ++ ys) r = front xs (front ys r) := by
  induction xs <;> simp_all [front]

def frame (xs : List (Col I A)) (l r : Word I A) : Tape I A :=
  (l,cons .left (front xs (cons .right r)))

variable [DecidableEq I] {g : Graph Q I A}

theorem advance (q : Q) (i : I) (p : Bool) (xs : List (Col I A))
    (hxs : ∀ c ∈ xs, c i ≠ none) (l r : Word I A) :
    Run g xs.length (.scan true q i p) (l,front xs r)
      (.scan true q i p) (front xs.reverse l,r) := by
  induction xs generalizing l with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.reverse_cons,front_append,List.length_cons]
    exact .cons (.next (hxs c (by simp))) .right
      (ih (fun c hc => hxs c (by simp [hc])) (cons (.col c) l))

variable {q t : Q} {i : I} {a : A}

theorem access {p : Bool} (h : g q (.use p i a) t)
    (xs : List (Col I A)) (hxs : ∀ c ∈ xs, c i ≠ none) (l r : Word I A) :
    Run g (xs.length+1) (.base q) (l,cons .left (front xs r))
      (.scan true q i p) (front xs.reverse (cons .left l),r) :=
  .cons (.enter h) .right (advance q i p xs hxs (cons .left l) r)

theorem push_window (h : g q (.use true i a) t) (xs : List (Col I A))
    (hxs : ∀ c ∈ xs, c i ≠ none) {c d : Col I A} (hc : c i = none) (hd : d i = none)
    (ys : List (Col I A)) (l r : Word I A) :
    Run g (2*xs.length+6) (.base q) (frame (xs ++ c :: d :: ys) l r)
      (.base t) (frame (xs ++ insert c i a :: d :: ys) l r) := by
  let w := front ys (cons .right r)
  let L := front xs.reverse (cons .left l)
  have h₁ := access h xs hxs l (cons (.col c) (cons (.col d) w))
  have h₂ := access (show converse g t (.use false i a) q from h)
    (xs ++ [insert c i a]) (by
      intro b hb
      rcases List.mem_append.mp hb with hb|hb
      · exact hxs _ hb
      obtain rfl := List.mem_singleton.mp hb
      simp [insert]) l (cons (.col d) w)
  simp only [List.length_append,List.length_singleton,List.reverse_append,List.reverse_singleton,
    front_append,front] at h₂
  have h₃ : Run (converse g) 2 (.scan true t i false)
      (cons (.col (insert c i a)) L,cons (.col d) w)
      (.top true t i) (cons (.col (insert c i a)) L,cons (.col d) w) :=
    .cons (.look hd) .right (.cons (.returnTop hd) .left .nil)
  have h₄ := (h₂.append h₃).backward
  simp only [converse_converse,reflect,Bool.not_true] at h₄
  rw [show 2*xs.length+6 = (2+(xs.length+1+1)+1)+(xs.length+1) by omega]
  simp only [frame,front_append,front]
  exact h₁.append (.cons (.push h hc) .right h₄)

end Stability.Transfer
