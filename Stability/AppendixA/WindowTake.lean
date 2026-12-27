import Stability.AppendixA.WindowTape
import Stability.AppendixA.WireFan

/-! Read the three letters at the right end of a frame. Each successful
read stores its bit in the control and leaves the same filler on the tape.
The return scan restores the cut without changing the frame. -/
noncomputable section
namespace Stability.WindowCode
open Panel Transfer Wire Counter.Print.Ordered
open Stream' (cons)

variable {m x n : ℕ} {H : Type} {l r : Outer m H} {w : Log m H} {v : Sheet m H}
  {b : Cells}

def fillers (r : Outer m H) := cons .left (cons .left (cons .left r))

namespace Take

private abbrev Triple := Bool × Bool × Bool

private inductive Phase
  | start | outward | first | second (a : Bool) | third (a b : Bool)
  | turn (t : Triple) | two (t : Triple) | one (t : Triple) | close (t : Triple)
  | inward (t : Triple) | done (t : Triple)
  deriving Fintype

private def bits (b : Cells) : Triple := (b 2,b 1,b 0)

private def stop : Cells ↪ Phase :=
  ⟨fun b => .done (bits b),by
    intro a b e
    obtain ⟨h₂,h₁,h₀⟩ : a 2 = b 2 ∧ a 1 = b 1 ∧ a 0 = b 0 := by
      simpa [bits] using e
    funext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂⟩

private inductive Edge : Wire.Graph Phase (Track m) (Ink H)
  | start : Edge .start (step (.cross true .left .left)) .outward
  | pass (c) : Edge .outward (step (.cross true (.col c) (.col c))) .outward
  | endmark : Edge .outward (step (.cross true .right .right)) .first
  | readA (a) : Edge .first (step (.cross true (bit a) .left)) (.second a)
  | readB (a b) : Edge (.second a) (step (.cross true (bit b) .left)) (.third a b)
  | readC (a b c) : Edge (.third a b) (step (.cross true (bit c) .left)) (.turn (a,b,c))
  | backA (t) : Edge (.turn t) (step (.cross false .left .left)) (.two t)
  | backB (t) : Edge (.two t) (step (.cross false .left .left)) (.one t)
  | backC (t) : Edge (.one t) (step (.cross false .left .left)) (.close t)
  | close (t) : Edge (.close t) (step (.cross false .right .right)) (.inward t)
  | back (t c) : Edge (.inward t) (step (.cross false (.col c) (.col c))) (.inward t)
  | stop (t) : Edge (.inward t) (step (.cross false .left .left)) (.done t)

private theorem split : Split (Edge (m := m) (H := H)) := by
  intro p c q d r h k
  cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
  all_goals try (right; apply Separate.read; simp; done)
  all_goals
    rename_i i j
    by_cases e : i = j
    · subst j; exact .inl ⟨rfl,rfl⟩
    exact .inr (.read (fun h => e (by first | exact bit_inj h | exact Letter.col.inj h)))

private theorem join : Join (Edge (m := m) (H := H)) := by
  intro p c q d r h k
  cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
  all_goals try (right; apply Separate.read; simp; done)
  all_goals
    rename_i i j
    by_cases e : i = j
    · subst j; exact .inl ⟨rfl,rfl⟩
    exact .inr (.read (fun h => e (Letter.col.inj h)))

private abbrev Route (m : ℕ) (H : Type) := Wire.Path (Edge (m := m) (H := H))

private theorem outward (xs : List (Column m H)) (l r : Outer m H) :
    ∃ w, w.length = xs.length+1 ∧ Route m H .outward (l,front xs (cons .right r))
      w .first (cons .right (front xs.reverse l),r) := by
  induction xs generalizing l with
  | nil => refine ⟨_,?_,.cons .endmark .right .nil⟩; rfl
  | cons c cs ih =>
    obtain ⟨w,hw,h⟩ := ih (cons (.col c) l)
    rw [List.reverse_cons,front_append]
    refine ⟨_,?_,.cons (.pass c) .right h⟩
    exact congrArg Nat.succ hw

private theorem inward (xs : List (Column m H)) (t : Triple) (l r : Outer m H) :
    ∃ w, w.length = xs.length+1 ∧
      Route m H (.inward t) (front xs (cons .left l),r) w (.done t)
        (l,cons .left (front xs.reverse r)) := by
  induction xs generalizing r with
  | nil => refine ⟨_,?_,.cons (.stop t) .left .nil⟩; rfl
  | cons c cs ih =>
    obtain ⟨w,hw,h⟩ := ih (cons (.col c) r)
    rw [List.reverse_cons,front_append]
    refine ⟨_,?_,.cons (.back t c) .left h⟩
    exact congrArg Nat.succ hw

private theorem remainder {p q : Phase} {t : Triple} {u y : Sheet m H} {a : Log m H}
    (h : Route m H p u w q y) (k : Route m H p u a (.done t) v) :
    ∃ z, Route m H q y z (.done t) v := by
  induction h generalizing a with
  | nil => exact ⟨_,k⟩
  | cons e f _ ih =>
    cases k with
    | nil => cases e
    | cons g j k =>
      rcases split e g with ⟨rfl,rfl⟩ | hn
      · obtain rfl := f.det j
        exact ih k
      exact (hn.excludes f j).elim

private theorem head {t : Triple} (h : Route m H .first (l,r) w (.done t) v) :
    ∃ a b c R, r = cons (bit a) (cons (bit b) (cons (bit c) R)) := by
  cases h with
  | cons e f h =>
    cases e with
    | readA a =>
      cases f
      cases h with
      | cons e f h =>
        cases e with
        | readB _ b =>
          cases f
          cases h with
          | cons e f h =>
            cases e with
            | readC _ _ c =>
              cases f
              exact ⟨a,b,c,_,rfl⟩

end Take

def takeCells (m : ℕ) (H : Type) : Wire.Fan (Track m) (Ink H) Cells where
  Q := Take.Phase
  finite := inferInstance
  edge := Take.Edge
  start := .start
  stop := Take.stop
  first := by intro _ _ h; cases h
  last := by intro b _ _ h; cases h
  split := Take.split
  join := Take.join
  silent := by intro _ _ _ h; cases h <;> rfl

theorem take_run (x n : ℕ) (b : Cells) (l r : Outer m H) :
    ∃ w, w.length ≤ 2*n+12 ∧ (takeCells m H).Exec
      (sheet x n l (splitTape b 0 l r).2) w b (sheet x n l (fillers r)) := by
  let xs := columns (tracks (Unary.start m H x)) n
  obtain ⟨w,hw,out⟩ := Take.outward xs (cons .left l) (splitTape b 0 l r).2
  obtain ⟨z,hz,back⟩ := Take.inward xs.reverse (Take.bits b) l (cons .right (fillers r))
  rw [List.reverse_reverse] at back
  refine ⟨_,?_,show Take.Route m H .start (frame xs l (splitTape b 0 l r).2)
      _ (.done (Take.bits b)) (frame xs l (fillers r)) from
    .cons .start .right (out.append
      (.cons (.readA (b 2)) .right
        (.cons (.readB (b 2) (b 1)) .right
          (.cons (.readC (b 2) (b 1) (b 0)) .right
            (.cons (.backA _) .left (.cons (.backB _) .left
              (.cons (.backC _) .left (.cons (.close _) .left back))))))))⟩
  simp only [List.length_cons,List.length_append,hw,hz,List.length_reverse,xs,length_columns]
  omega

theorem take_forward (h : (takeCells m H).Exec (sheet x n l r) w b v) :
    ∃ R, r = (splitTape b 0 l R).2 ∧ v = sheet x n l (fillers R) := by
  let xs := columns (tracks (Unary.start m H x)) n
  obtain ⟨_,_,out⟩ := Take.outward xs (cons .left l) r
  obtain ⟨_,h'⟩ := Take.remainder (t := Take.bits b) (.cons .start .right out) h
  obtain ⟨a,d,c,R,rfl⟩ := Take.head h'
  obtain ⟨_,_,ht⟩ := take_run x n ![c,d,a] l R
  obtain ⟨rfl,_,hv⟩ := h.unique ht
  exact ⟨R,rfl,hv⟩

end Stability.WindowCode
