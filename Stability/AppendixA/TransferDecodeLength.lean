import Stability.AppendixA.TransferDecode

/-! # Physical steps on unbounded tapes

The length of the decoded stack locates the single cell changed by
a write. Conversely, the physical relation supplies a genuine scan,
with an exact running time even in the absence of a right marker. -/
namespace Stability.Transfer
open Stream' (cons)
open Decode

variable {I A Q H : Type}

theorem Decode.filter_length {xs : List (Col I A)} {i : I}
    (h : ∀ c ∈ xs, c i ≠ none) :
    (xs.filterMap (fun c => c i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp (h c (by simp))
    simp only [List.filterMap_cons,ha,List.length_cons]
    exact congrArg Nat.succ (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem contents_length {xs : List (Col I A)} {c : Col I A} {i : I}
    (h : ∀ w ∈ xs, w i ≠ none) (hc : c i = none) (l r : Word I A) :
    (Transfer.contents (l,cons .left (front xs (cons (.col c) r))) i).length = xs.length := by
  have he : Initial [] (track i (cons (.col c) r)) := hc
  rw [contents_left,List.length_reverse,(he.front_append h).block_eq,
    List.append_nil,filter_length h]

variable [DecidableEq I] {i : I} {a : A} {x y : Tape I A}

theorem Physical.push (h : Physical (.use true i a) x y) :
    contents y = Logical.put (Transfer.contents x) i a :=
  Writes.contents h

theorem Physical.pop (h : Physical (.use false i a) x y) :
    contents x = Logical.put (Transfer.contents y) i a :=
  Writes.contents h

theorem Writes.length (h : Writes i a x y) :
    (Transfer.contents y i).length = (Transfer.contents x i).length + 1 := by
  rw [h.contents,Logical.put_at,List.length_cons]

theorem Writes.window (h : Writes i a x y) :
    ∃ (xs : List (Col I A)) (c d : Col I A) (l r : Word I A),
      xs.length = (Transfer.contents x i).length ∧ (∀ w ∈ xs, w i ≠ none) ∧
      c i = none ∧ d i = none ∧
      x = (l,cons .left (front xs (cons (.col c) (cons (.col d) r)))) ∧
      y = (l,cons .left (front xs (cons (.col (insert c i a)) (cons (.col d) r)))) := by
  obtain ⟨xs,c,d,l,r,hp,hc,hd,rfl,rfl⟩ := h
  exact ⟨xs,c,d,l,r,(contents_length hp hc _ _).symm,hp,hc,hd,rfl,rfl⟩

variable {g : Graph Q I A} {q t : Q}

/-- The two return transfers inspect the cell immediately after the
new top. No assumption is made on the remaining stream. -/
theorem Writes.run (h : Writes i a x y) (e : g q (.use true i a) t) :
    Run g (2 * (Transfer.contents x i).length + 6) (.base q) x (.base t) y := by
  obtain ⟨xs,c,d,l,r,hp,hc,hd,rfl,rfl⟩ := h
  let L := front xs.reverse (cons .left l)
  have hin := access e xs hp l (cons (.col c) (cons (.col d) r))
  have hout := access (show converse g t (.use false i a) q from e)
    (xs ++ [insert c i a]) (by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact hp _ hw
      obtain rfl := List.mem_singleton.mp hw
      simp [insert]) l (cons (.col d) r)
  simp only [List.length_append,List.length_singleton,List.reverse_append,
    List.reverse_singleton,front_append,front] at hout
  have check : Run (converse g) 2 (.scan true t i false)
      (cons (.col (insert c i a)) L,cons (.col d) r)
      (.top true t i) (cons (.col (insert c i a)) L,cons (.col d) r) :=
    .cons (.look hd) .right (.cons (.returnTop hd) .left .nil)
  have back := (hout.append check).backward
  simp only [converse_converse,reflect,Bool.not_true] at back
  rw [contents_length hp hc,show 2*xs.length+6 = (2+(xs.length+1+1)+1)+(xs.length+1) by omega]
  exact hin.append (.cons (.push e hc) .right back)

noncomputable def duration (c : Op I A) (x y : Tape I A) : ℕ :=
  match c with
  | .idle => 1
  | .use true i _ => 2 * (Transfer.contents x i).length + 6
  | .use false i _ => 2 * (Transfer.contents y i).length + 6

theorem Physical.run {c : Op I A} (h : Physical c x y) (e : g q c t) :
    Run g (duration c x y) (.base q) x (.base t) y := by
  cases c with
  | idle =>
    obtain rfl : y = x := h
    exact .cons (.stay e) .idle .nil
  | use p i a =>
    cases p with
    | true => exact Writes.run h e
    | false =>
      have hr := (Writes.run (show Writes i a y x from h)
        (show converse g t (.use true i a) q from e)).backward
      simpa only [converse_converse,reflect,duration] using hr

end Stability.Transfer
