import Stability.AppendixA.Window

/-!
# Binary implementation of stack machines with exchange

One bit in the control identifies which side of the cut holds the first
stack. Both orientations represent valid configurations on every tape.
-/

namespace Stability.Exchange

open Stability.Binary (Code exec)
open Stability.Binary.Code
open Stream'

variable {Q J : Type}

abbrev Config (Q : Type) := PortWalk.Tape.Config (Q × Bool)

def encode (b : Bool) (p : Pair Q Tape) : Config Q :=
  ((p.1,b),if b then tape p.2.2 p.2.1 else tape p.2.1 p.2.2)

def decode (u : Config Q) : Pair Q Tape :=
  let l : Tape := fun i => u.2 (.negSucc i)
  let r : Tape := fun i => u.2 (.ofNat i)
  if u.1.2 then (u.1.1,r,l) else (u.1.1,l,r)

@[simp] theorem decode_encode (b : Bool) (p : Pair Q Tape) :
    decode (encode b p) = p := by cases b <;> rfl

theorem encode_decode (u : Config Q) : encode u.1.2 (decode u) = u := by
  obtain ⟨⟨q,b⟩,x⟩ := u
  obtain ⟨l,r,rfl⟩ := unpack x
  cases b <;> rfl

def Fits (r : Rule Q) (p : Pair Q Tape) :=
  p.1 = r.src ∧ take r.a.length p.2.1 = r.a ∧ take r.b.length p.2.2 = r.b

def apply (r : Rule Q) (p : Pair Q Tape) :=
  after r appendStream' (drop r.a.length p.2.1) (drop r.b.length p.2.2)

theorem fits_iff (r : Rule Q) (p : Pair Q Tape) :
    Fits r p ↔ ∃ x y, p = before r appendStream' x y := by
  constructor
  · rintro ⟨hq,ha,hb⟩
    refine ⟨drop r.a.length p.2.1,drop r.b.length p.2.2,Prod.ext hq (Prod.ext ?_ ?_)⟩
    · exact ((congrArg (fun w => appendStream' w (drop r.a.length p.2.1)) ha).symm.trans
        (append_take_drop _ _)).symm
    · exact ((congrArg (fun w => appendStream' w (drop r.b.length p.2.2)) hb).symm.trans
        (append_take_drop _ _)).symm
  · rintro ⟨x,y,rfl⟩
    exact ⟨rfl,take_word _ _,take_word _ _⟩

def Balanced (r : Rule Q) := r.c.length + r.d.length = r.a.length + r.b.length

variable [DecidableEq Q]

def attempt (r : Rule Q) (q : Q) (b : Bool) (miss : Code (Q × Bool)) :=
  let hit := jump (r.dst,xor b r.swap)
  if q = r.src then
    if b then window r.b r.a r.d r.c hit miss else window r.a r.b r.c r.d hit miss
  else miss

theorem attempt_hit {r : Rule Q} {p : Pair Q Tape} (len : Balanced r) (b : Bool)
    (miss : Code (Q × Bool)) (h : Fits r p) :
    exec (attempt r p.1 b miss) (encode b p).2 =
      some (encode (xor b r.swap) (apply r p)) := by
  obtain ⟨hq,ha,hb⟩ := h
  have hr : r.d.length + r.c.length = r.b.length + r.a.length := by
    unfold Balanced at len; omega
  have h₁ : r.c.length + r.d.length = r.a.length + r.b.length := len
  cases b <;> cases hs : r.swap <;>
    simp [attempt,hq,encode,window_eq h₁,window_eq hr,ha,hb,apply,after,hs,exec]

theorem attempt_miss {r : Rule Q} {p : Pair Q Tape} (len : Balanced r) (b : Bool)
    (miss : Code (Q × Bool)) (h : ¬Fits r p) :
    exec (attempt r p.1 b miss) (encode b p).2 = exec miss (encode b p).2 := by
  have hr : r.d.length + r.c.length = r.b.length + r.a.length := by
    unfold Balanced at len; omega
  have h₁ : r.c.length + r.d.length = r.a.length + r.b.length := len
  by_cases hq : p.1 = r.src
  · have hx : ¬ (take r.a.length p.2.1 = r.a ∧ take r.b.length p.2.2 = r.b) :=
      fun he => h ⟨hq,he⟩
    have hy := mt And.symm hx
    cases b <;> simp [attempt,hq,encode,window_eq h₁,window_eq hr,hx,hy]
  · simp [attempt,hq]

variable (M : Table J Q)

def scan (q : Q) (b : Bool) : List J → Code (Q × Bool)
  | [] => halt
  | List.cons j js => attempt (M j) q b (scan q b js)

theorem scan_spec (len : ∀ j, Balanced (M j)) (p : Pair Q Tape) (b : Bool) (js : List J) :
    (exec (scan M p.1 b js) (encode b p).2 = none ∧ ∀ j ∈ js, ¬Fits (M j) p) ∨
    (∃ q c, InfStep M p q ∧ exec (scan M p.1 b js) (encode b p).2 = some (encode c q)) := by
  induction js with
  | nil => exact .inl ⟨rfl,by simp⟩
  | cons j js ih =>
    rw [scan]
    by_cases h : Fits (M j) p
    · right
      refine ⟨_,_,?_,attempt_hit (len j) b _ h⟩
      obtain ⟨x,y,rfl⟩ := (fits_iff _ _).mp h
      exact ⟨j,x,y,rfl,by simp [apply,before,drop_append_stream]⟩
    · rw [attempt_miss (len j) b _ h]
      rcases ih with ⟨e,k⟩ | hi
      · exact .inl ⟨e,by simpa [h] using k⟩
      · exact .inr hi

def program (js : List J) : Binary.Program (Q × Bool) := fun v => scan M v.1 v.2 js

open PortWalk

theorem table_immortal {js : List J} (all : ∀ j, j ∈ js) (len : ∀ j, Balanced (M j))
    (det : Deterministic (InfStep M)) :
    (∃ u, Infinite (Binary.run (program M js)) u) ↔ Immortal (InfStep M) := by
  constructor
  · rintro ⟨_,v,rfl,hv⟩
    refine ⟨decode ∘ v,fun n => ?_⟩
    have e := hv n
    have hc := scan_spec M len (decode (v n)) (v n).1.2 js
    have he : exec (scan M (decode (v n)).1 (v n).1.2 js)
        (encode (v n).1.2 (decode (v n))).2 = some (v (n+1)) := by
      have eq : (decode (v n)).1 = (v n).1.1 := by simp [decode]; split <;> rfl
      rw [encode_decode,eq]
      exact e
    rcases hc with ⟨h,_⟩ | ⟨q,c,h,k⟩
    · rw [he] at h; contradiction
    · have hv' := Option.some.inj (he.symm.trans k)
      simpa [Function.comp,hv'] using (show InfStep M (decode (v n))
        (decode (encode c q)) by simpa using h)
  · rintro ⟨x,hx⟩
    refine ⟨encode false (x 0),infinite_of_invariant
      (P := fun u => ∃ i b, u = encode b (x i)) ?_ ⟨0,false,rfl⟩⟩
    rintro _ ⟨i,b,rfl⟩
    rcases scan_spec M len (x i) b js with ⟨_,he⟩ | ⟨q,c,h,k⟩
    · obtain ⟨j,u,v,e,_⟩ := hx i
      exact (he j (all j) ((fits_iff _ _).mpr ⟨_,_,e⟩)).elim
    · rw [det h (hx i)] at k
      exact ⟨_,k,i+1,c,rfl⟩

variable [Fintype J] [Fintype Q]

/-- The states of this concrete binary machine are the nodes of finitely
many instruction trees, with one jump for each control and orientation. -/
theorem binary_iff {js : List J} (all : ∀ j, j ∈ js) (len : ∀ j, Balanced (M j))
    (det : Deterministic (FinStep M)) :
    (∃ u, Infinite (Binary.machine (program M js)).run u) ↔ ∀ n, ∃ p, Long (FinStep M) n p :=
  (Binary.immortal _).trans ((table_immortal M all len
    (deterministic (reads M) det)).trans (immortal_iff M))

end Stability.Exchange
