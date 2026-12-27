import Stability.AppendixA.CounterCodes
import Stability.AppendixA.CounterRows

/-! # Printing binary instructions directly from the exchange rules

During a prefix test the failure continuation rewinds by the number of
bits already read. Using the suffix length lets a single list recursion
construct all these continuations.
-/

namespace Stability.Counter.Print
open Encodable

def skipBook (d : Fin 3) (n : ℕ) (c : Book) : Book :=
  n.rec c fun _ t => bitBook d false true t t

def putBook (w : Bits) (c : Book) : Book :=
  w.foldr (fun a t => bitBook 2 a a t t) c

def chooseBit (a : Bool) (hit miss : Book) :=
  bitBook 2 false true (if a then miss else hit) (if a then hit else miss)

def testBook (n : ℕ) (w : Bits) (yes no : Book) : Book :=
  List.recOn w (skipBook 0 n yes)
    (fun a s t => chooseBit a t (skipBook 0 (n-s.length) no))

def windowBook (a b c d : Bits) (yes no : Book) :=
  skipBook 0 a.length
    (testBook (a.reverse ++ b).length (a.reverse ++ b)
      (putBook (c.reverse ++ d) (skipBook 0 d.length yes))
      (skipBook 2 a.length no))

variable {Q : Type} (name : Q → ℕ)

theorem book_back (n : ℕ) (c : Binary.Code Q) :
    book name (Exchange.back n c) = skipBook 0 n (book name c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Exchange.back,book,ih]
    rfl

theorem book_go (n : ℕ) (c : Binary.Code Q) :
    book name (Exchange.go n c) = skipBook 2 n (book name c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Exchange.go,book,ih]
    rfl

theorem book_write (w : Bits) (c : Binary.Code Q) :
    book name (Exchange.write w c) = putBook w (book name c) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Exchange.write,book,ih]
    rfl

theorem book_test_aux (w : Bits) (yes no : Binary.Code Q) (n : ℕ) (hn : w.length ≤ n) :
    book name (Exchange.test w (Exchange.back (n-w.length) yes)
      (Exchange.back (n-w.length) no)) = testBook n w (book name yes) (book name no) := by
  induction w with
  | nil => exact book_back name n yes
  | cons a w ih =>
    rw [List.length_cons] at hn
    have e (v : Binary.Code Q) :
        Exchange.back 1 (Exchange.back (n-(a::w).length) v) = Exchange.back (n-w.length) v := by
      rw [show n-w.length = n-(a::w).length+1 by simp;omega]
      rfl
    rw [Exchange.test]
    simp only [e]
    specialize ih (by omega)
    cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true,book,ih,book_back] <;> rfl

theorem book_test (w : Bits) (yes no : Binary.Code Q) :
    book name (Exchange.test w yes no) = testBook w.length w (book name yes) (book name no) := by
  have h := book_test_aux name w yes no w.length le_rfl
  rw [Nat.sub_self] at h
  exact h

theorem book_window (a b c d : Bits) (yes no : Binary.Code Q) :
    book name (Exchange.window a b c d yes no) =
      windowBook a b c d (book name yes) (book name no) := by
  rw [Exchange.window,book_back,book_test,book_write,book_back,book_go]
  rfl

abbrev Oriented := Control × Bool

def attemptBook (q : Oriented) (r : Rule) (miss : Book) :=
  let hit := jumpBook (encode (r.2.1,xor q.2 r.2.2.2.2.2.2))
  let a := r.2.2.1
  let b := r.2.2.2.1
  let c := r.2.2.2.2.1
  let d := r.2.2.2.2.2.1
  if q.1 = r.1 then
    if q.2 then windowBook b a d c hit miss else windowBook a b c d hit miss
  else miss

def scanBook (q : Oriented) (rs : List Rule) :=
  rs.foldr (attemptBook q) haltBook

variable {N : ℕ}

def orient (q : State N × Bool) : Oriented := (state q.1,q.2)
def number (q : State N × Bool) : ℕ := encode (orient q)

theorem number_inj : Function.Injective (number (N := N)) := by
  rintro ⟨s,b⟩ ⟨t,c⟩ e
  have h := Encodable.encode_injective e
  simpa [orient,state_inj.eq_iff] using h

theorem book_attempt (q : State N) (b : Bool) (r : Exchange.Rule (State N))
    (miss : Binary.Code (State N × Bool)) :
    book number (Exchange.attempt r q b miss) =
      attemptBook (orient (q,b)) (rule r) (book number miss) := by
  by_cases e : q = r.src
  · cases b <;> simp [Exchange.attempt,e,attemptBook,rule,orient,book_window,book,number]
  simp [Exchange.attempt,e,attemptBook,rule,orient,state_inj.ne e]

theorem book_scan (P : Program N) (q : State N × Bool) (js : List (Inst N)) :
    book number (Exchange.scan (table P) q.1 q.2 js) =
      scanBook (orient q) (js.map (fun j => rule (table P j))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [Exchange.scan,book_attempt,ih]
    rfl

def both (q : Control) : List Oriented := [(q,false),(q,true)]

def states (N : ℕ) := (allStates N).flatMap (fun q => [(q,false),(q,true)])

theorem states_all (q : State N × Bool) : q ∈ states N := by
  rcases q with ⟨q,b⟩
  cases b <;> simp [states,state_all]

def pages (qs : List Control) (rs : List Rule) : List Row :=
  (qs.flatMap both).flatMap (fun q => page (encode q) (scanBook q rs))

def rows (p : Source) := pages (allControls p) (rules p)

theorem rows_eq (p : Source) :
    rows p = textRows number (binary (compile p)) (states p.length) := by
  have he : (allControls p).flatMap both = (states p.length).map orient := by
    rw [controls_eq,List.flatMap_map,states,List.map_flatMap]
    rfl
  rw [rows,pages,he,rules_eq,List.flatMap_map,textRows]
  apply congrArg (fun f => (states p.length).flatMap f)
  funext q
  unfold binary Exchange.program
  rw [book_scan]
  rfl

theorem rows_print (p : Source) : Prints (rows p) (sourceMachine p) := by
  rw [rows_eq]
  exact textRows_prints number _ number_inj states_all

end Stability.Counter.Print
