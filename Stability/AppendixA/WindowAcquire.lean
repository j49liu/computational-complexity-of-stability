import Stability.AppendixA.WindowMark
import Stability.AppendixA.WindowShift
import Stability.AppendixA.WindowTake

/-! Read the direction and the three cells on the chosen side of the
cut. A successful scan forces a valid input frame and binary letters
at all three sampled positions. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)


open Counter.Print.Ordered
variable {m x n : ℕ} {H : Type} [Fintype H] {d : Fin 3} {b : Cells}
  {u v : Sheet m H} {w : Log m H} {h : Fin 3 → Fin 3}

def align (h : Fin 3 → Fin 3) (m : ℕ) (H : Type) [Fintype H] (d : Fin 3) : Circuit m H :=
  (Reader.check m H).seq (shift m H (h d)) none

theorem align_silent (d : Fin 3) : Silent (align h m H d) := Reader.silent.seq shift_silent

def acquire (h : Fin 3 → Fin 3) (m : ℕ) (H : Type) [Fintype H] : Fan (Track m) (Ink H) Token :=
  ((Mark.read m H).attach (align h m H) align_silent).thenDo (fun _ => takeCells m H)

theorem acquire_run (h : Fin 3 → Fin 3) (hn : x+1 < n) (d : Fin 3) (b : Cells)
    (l r : Outer m H) :
    ∃ w, w.length ≤ 10*n+48 ∧ (acquire h m H).Exec
      (marked d x n (splitTape b (h d) l r)) w (d,b) (sheet x n l (fillers r)) := by
  let s := splitTape b (h d) l r
  obtain ⟨a,ha,ea⟩ := Mark.step_run d s.1
    (front (Transfer.columns (tracks (Unary.start m H x)) n) (cons .right s.2))
  obtain ⟨c,hc,ec⟩ := Reader.replay hn s.1 s.2
  obtain ⟨e,he,ee⟩ := shift_run x n b (h d) l r
  obtain ⟨f,hf,ef⟩ := take_run x n b l r
  have g := ea.attach (b := align h m H) (ec.seq ee none) align_silent
  refine ⟨_,?_,g.next (q := fun _ => takeCells m H) ef⟩
  simp only [List.length_append,List.length_cons]
  omega

theorem acquire_forward (a : (acquire h m H).Exec u w (d,b) v) :
    ∃ x n l r, x+1 < n ∧ u = marked d x n (splitTape b (h d) l r) ∧
      v = sheet x n l (fillers r) := by
  unfold acquire at a
  obtain ⟨_,_,_,_,ea,eb⟩ := a.cut
  obtain ⟨_,_,_,_,ec,ed⟩ := ea.detach
  unfold align at ed
  obtain ⟨_,_,_,_,ee,ef⟩ := ed.cut
  obtain ⟨x,k,L,R,rfl,_,rfl⟩ := Reader.forward ee
  obtain ⟨l,R',rfl⟩ := shift_preserves ef
  obtain ⟨r,rfl,rfl⟩ := take_forward eb
  have he := shift_invert ef
  obtain ⟨L',R',rfl,hs⟩ := Mark.step_forward ec
  obtain ⟨rfl,hR⟩ := Prod.mk.inj hs
  obtain ⟨_,rfl⟩ := cons_inj hR
  exact ⟨x,_,l,r,by omega,by rw [← he]; rfl,rfl⟩


end Stability.WindowCode

