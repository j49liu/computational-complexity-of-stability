import Stability.AppendixA.Binary
import Stability.AppendixA.ExchangeLimit

/-!
# Reading and rewriting a bounded tape window

The first cell on the right of the cut has index zero. Rewinding by the
length of the left prefix makes the entire test a right-facing word.
Every failed test restores the starting cut.
-/

namespace Stability.Exchange

open Stability.Binary (Code exec edit)
open Stability.Binary.Code
open Stream'

variable {Q : Type}

def tape (l r : Tape) : Binary.Bits
  | .ofNat k => r k
  | .negSucc k => l k

theorem unpack (x : Binary.Bits) : ∃ l r, x = tape l r :=
  ⟨fun i => x (.negSucc i),fun i => x (.ofNat i),funext fun k => by cases k <;> rfl⟩

theorem tape_inj {l r s t} (h : tape l r = tape s t) : l = s ∧ r = t :=
  ⟨funext fun i => congrFun h (.negSucc i),funext fun i => congrFun h (.ofNat i)⟩

theorem rewind (a : Bool) (l r : Tape) :
    edit (tape (cons a l) r) 0 (r 0) = tape l (cons a r) := by
  funext k
  cases k with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (if Int.ofNat (n+1) + (-1) = 0 then r 0 else
        tape (cons a l) r (Int.ofNat (n+1) + (-1))) = r n
      rw [show Int.ofNat (n+1) + (-1) = Int.ofNat n by change ((n+1:ℕ):ℤ) + (-1) = (n : ℤ); omega]
      cases n <;> rfl
  | negSucc n =>
    change (if Int.negSucc n + (-1) = 0 then r 0 else
      tape (cons a l) r (Int.negSucc n + (-1))) = l n
    rw [show Int.negSucc n + (-1) = Int.negSucc (n+1) by omega]
    rfl

theorem advance (a b : Bool) (l r : Tape) :
    edit (tape l (cons a r)) 2 b = tape (cons b l) r := by
  funext k
  cases k with
  | ofNat n =>
    change (if Int.ofNat n + 1 = 0 then b else tape l (cons a r) (Int.ofNat n + 1)) = r n
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) by change (n:ℤ) + 1 = ((n+1:ℕ):ℤ); omega]
    rfl
  | negSucc n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (if Int.negSucc (n+1) + 1 = 0 then b else
        tape l (cons a r) (Int.negSucc (n+1) + 1)) = l n
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      rfl

def back : ℕ → Code Q → Code Q
  | 0, c => c
  | n+1, c => bit 0 id (back n c) (back n c)

def go : ℕ → Code Q → Code Q
  | 0, c => c
  | n+1, c => bit 2 id (go n c) (go n c)

theorem back_step (n : ℕ) (c : Code Q) (a : Bool) (l r : Tape) :
    exec (back (n+1) c) (tape (cons a l) r) =
      exec (back n c) (tape l (cons a r)) := by
  rw [back,exec,← rewind]
  change (if r 0 then _ else _) = _
  cases h : r 0 <;> rfl

theorem go_step (n : ℕ) (c : Code Q) (a : Bool) (l r : Tape) :
    exec (go (n+1) c) (tape l (cons a r)) =
      exec (go n c) (tape (cons a l) r) := by
  rw [go,exec,← advance a]
  change (if a then _ else _) = _
  cases a <;> rfl

theorem back_word (w : Bits) (c : Code Q) (l r : Tape) :
    exec (back w.length c) (tape (w ++ₛ l) r) =
      exec c (tape l (w.reverse ++ₛ r)) := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,cons_append_stream,back_step,ih,List.reverse_cons,
      append_append_stream]
    rfl

theorem go_word (w : Bits) (c : Code Q) (l r : Tape) :
    exec (go w.length c) (tape l (w ++ₛ r)) =
      exec c (tape (w.reverse ++ₛ l) r) := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons,cons_append_stream,go_step,ih,List.reverse_cons,
      append_append_stream]
    rfl

def test : Bits → Code Q → Code Q → Code Q
  | [], yes, _ => yes
  | List.cons a w, yes, no =>
    let hit := test w (back 1 yes) (back 1 no)
    let miss := back 1 no
    bit 2 id (if a then miss else hit) (if a then hit else miss)

theorem back_one (c : Code Q) (a : Bool) (l r : Tape) :
    exec (back 1 c) (tape (cons a l) r) = exec c (tape l (cons a r)) :=
  back_step 0 c a l r

theorem test_word (w : Bits) (yes no : Code Q) (l r : Tape) :
    exec (test w yes no) (tape l r) =
    if take w.length r = w then exec yes (tape l r) else exec no (tape l r) := by
  induction w generalizing yes no l r with
  | nil => simp [test,take_zero]
  | cons a w ih =>
    obtain ⟨s,b,he⟩ : ∃ s b, r = cons b s := ⟨r.tail,r.head,(Stream'.eta _).symm⟩
    subst r
    rw [test,exec]
    change (if b then _ else _) = _
    cases b <;> cases a <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,id_eq,advance,ih,
        List.length_cons,take_succ_cons,List.cons.injEq,true_and,false_and,
        Bool.true_eq_false,back_one]


def write : Bits → Code Q → Code Q
  | [], c => c
  | List.cons a w, c => bit 2 (fun _ => a) (write w c) (write w c)

theorem write_word (w u : Bits) (c : Code Q) (l r : Tape) (h : w.length = u.length) :
    exec (write w c) (tape l (u ++ₛ r)) =
      exec c (tape (w.reverse ++ₛ l) r) := by
  induction w generalizing u l with
  | nil => cases u <;> simp_all [write]
  | cons a w ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      rw [write,exec,cons_append_stream]
      simp only [advance,ite_self,List.reverse_cons,append_append_stream]
      exact ih u _ (by simpa using h)

def window (a b c d : Bits) (yes no : Code Q) : Code Q :=
  back a.length (test (a.reverse ++ b)
    (write (c.reverse ++ d) (back d.length yes)) (go a.length no))

theorem take_word (w : Bits) (x : Tape) : take w.length (w ++ₛ x) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [List.length_cons,cons_append_stream,take_succ_cons,ih]

/-- A hit consumes precisely the tested window. A miss leaves both
streams unchanged for the next candidate in the table. -/
theorem window_eq {a b c d : Bits} (len : c.length + d.length = a.length + b.length)
    (yes no : Code Q) (l r : Tape) :
    exec (window a b c d yes no) (tape l r) =
      if take a.length l = a ∧ take b.length r = b then
        exec yes (tape (c ++ₛ drop a.length l) (d ++ₛ drop b.length r))
      else exec no (tape l r) := by
  let u := take a.length l
  let v := take b.length r
  let x := drop a.length l
  let y := drop b.length r
  have hu : u.length = a.length := length_take _ _
  have hv : v.length = b.length := length_take _ _
  have hl : u ++ₛ x = l := append_take_drop _ _
  have hr : v ++ₛ y = r := append_take_drop _ _
  have hw : (u.reverse ++ v).length = (a.reverse ++ b).length := by simp [hu,hv]
  have he : u.reverse ++ v = a.reverse ++ b ↔ u = a ∧ v = b := by
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp [hu])
      exact ⟨by simpa using congrArg List.reverse h₁,h₂⟩
    · intro h
      rw [h.1,h.2]
  unfold window
  conv_lhs => rw [← hl,← hr,← hu,back_word,← append_append_stream,test_word,
    ← hw,take_word]
  simp only [he]
  split
  · rw [write_word _ _ _ _ _ (by simp [hu,hv,len]),
      List.reverse_append,List.reverse_reverse,append_append_stream,
      ← show d.reverse.length = d.length from List.length_reverse,back_word,List.reverse_reverse]
  · rw [append_append_stream,← show u.reverse.length = u.length from List.length_reverse,go_word,
      List.reverse_reverse,hl,hr]

end Stability.Exchange
