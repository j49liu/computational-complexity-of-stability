import Stability.AppendixA.WindowTape
import Stability.AppendixA.PanelOutward

/-! Slide one binary letter from the left of an entire frame to its right.
The outbound scan remembers the bit. The return scan shifts each column
one position left, carrying one column at a time. -/
noncomputable section
namespace Stability.WindowCode
open Panel Transfer Wire
open Stream' (cons)

variable {m x n : ℕ} {H : Type} {l r L : Outer m H} {w : Log m H} {u : Sheet m H}

namespace Slide

open scoped Classical in
private inductive Phase (m : ℕ) (H : Type)
  | start | marked (b : Bool) | openFrame (b : Bool) | scan (b : Bool) | turn (b : Bool)
  | carry (a : Option (Column m H)) | close | done
  deriving Fintype

private def letter : Option (Column m H) → Symbol m H
  | none => .right
  | some c => .col c

private theorem letter_inj : Function.Injective (letter (m := m) (H := H)) := by
  intro a b e
  cases a <;> cases b <;> simp_all [letter]

private inductive Edge : Bare (Phase m H) (Track m) (Ink H)
  | read (b) : Edge .start (.cross false (bit b) .left) (.marked b)
  | flag (b) : Edge (.marked b) (.cross true .left .left) (.openFrame b)
  | enter (b) : Edge (.openFrame b) (.cross true .left .left) (.scan b)
  | pass (b c) : Edge (.scan b) (.cross true (.col c) (.col c)) (.scan b)
  | endmark (b) : Edge (.scan b) (.cross true .right .right) (.turn b)
  | turn (b) : Edge (.turn b) (.cross false .right (bit b)) (.carry none)
  | shift (a c) : Edge (.carry a) (.cross false (.col c) (letter a)) (.carry (some c))
  | finish (a) : Edge (.carry a) (.cross false .left (letter a)) .close
  | stop : Edge .close (.cross false .left .left) .done

private def plain (m : ℕ) (H : Type) [Fintype H] : Plain (Phase m H) (Track m) (Ink H) where
  edge := Edge
  start := .start
  stop := .done
  first := by intro _ _ h; cases h
  last := by intro _ _ h; cases h
  split := by
    intro p c q d r h k
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp; done)
    all_goals
      rename_i i j
      by_cases e : i = j
      · subst j; exact .inl ⟨rfl,rfl⟩
      exact .inr (.read (fun h => e (by first | exact bit_inj h | exact Letter.col.inj h)))
  join := by
    intro p c q d r h k
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp; done)
    case shift.shift a c b =>
      by_cases e : a = b
      · subst b; exact .inl ⟨rfl,rfl⟩
      exact .inr (.read (fun h => e (letter_inj h)))
    all_goals
      rename_i i j
      by_cases e : i = j
      · subst j; exact .inl ⟨rfl,rfl⟩
      exact .inr (.read (fun h => e (by first
        | exact bit_inj h | exact Letter.col.inj h | exact letter_inj h)))

private abbrev Route (m : ℕ) (H : Type) := Wire.Path (Wire.Erased (Edge (m := m) (H := H)))

private theorem outbound (xs : List (Column m H)) (b : Bool) (l r : Outer m H) :
    ∃ w, w.length = xs.length ∧ Route m H (.scan b) (l,front xs r)
      w (.scan b) (front xs.reverse l,r) := by
  induction xs generalizing l with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons c cs ih =>
    obtain ⟨w,hw,h⟩ := ih (cons (.col c) l)
    rw [List.reverse_cons,front_append]
    refine ⟨_,?_,.cons (.mk (.pass b c)) .right h⟩
    exact congrArg Nat.succ hw

private theorem inbound (xs : List (Column m H)) (a : Option (Column m H)) (l r : Outer m H) :
    ∃ w, w.length = xs.length+2 ∧
      Route m H (.carry a) (front xs (cons .left (cons .left l)),r) w .done
        (l,cons .left (front xs.reverse (cons (letter a) r))) := by
  induction xs generalizing a r with
  | nil => refine ⟨_,?_,.cons (.mk (.finish a)) .left (.cons (.mk .stop) .left .nil)⟩; rfl
  | cons c cs ih =>
    obtain ⟨w,hw,h⟩ := ih (some c) (cons (letter a) r)
    rw [List.reverse_cons,front_append]
    refine ⟨_,?_,.cons (.mk (.shift a c)) .left h⟩
    exact congrArg Nat.succ hw

private theorem read_head {v : Outer m H}
    (h : Route m H .start (L,v) w .done u) : ∃ b l, L = cons (bit b) l := by
  cases h with
  | cons e a k =>
    cases e with
    | mk e =>
      cases e with
      | read b => cases a; exact ⟨b,_,rfl⟩

end Slide

def slide (m : ℕ) (H : Type) [Fintype H] : Circuit m H := (Slide.plain m H).graph
theorem slide_silent [Fintype H] : Silent (slide m H) := (Slide.plain m H).silent

variable [Fintype H]

theorem slide_run (x n : ℕ) (b : Bool) (l r : Outer m H) :
    ∃ w, w.length ≤ 3*n+12 ∧
      (slide m H).Exec (sheet x n (cons (bit b) l) r) w (sheet x n l (cons (bit b) r)) := by
  let xs := columns (tracks (Unary.start m H x)) n
  obtain ⟨v,hv,out⟩ := Slide.outbound xs b (cons .left (cons .left l)) (cons .right r)
  obtain ⟨w,hw,back⟩ := Slide.inbound xs.reverse none l (cons (bit b) r)
  rw [List.reverse_reverse] at back
  refine ⟨_,?_,show Slide.Route m H .start (frame xs (cons (bit b) l) r) _ .done
      (frame xs l (cons (bit b) r)) from
    .cons (.mk (.read b)) .left (.cons (.mk (.flag b)) .right
      (.cons (.mk (.enter b)) .right (out.append
        (.cons (.mk (.endmark b)) .right (.cons (.mk (.turn b)) .left back)))))⟩
  simp only [List.length_cons,List.length_append,hv,hw,List.length_reverse,xs,length_columns]
  omega

theorem slide_invert (h : (slide m H).Exec (sheet x n L r) w u) :
    ∃ b l, L = cons (bit b) l ∧ u = sheet x n l (cons (bit b) r) := by
  obtain ⟨b,l,rfl⟩ := Slide.read_head (L := L) h
  obtain ⟨_,_,hs⟩ := slide_run x n b l r
  exact ⟨b,l,rfl,(h.unique hs).2⟩

end Stability.WindowCode
