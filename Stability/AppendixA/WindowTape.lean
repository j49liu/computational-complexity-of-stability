import Stability.AppendixA.WindowCode
import Stability.AppendixA.PanelFrames

/-! Moving a three-cell window through two exterior streams.
The left stream starts with position minus one. The right stream
starts with position zero. The cell at position i in the window
has label slot i, so the three labels in physical order are 2, 1, 0. -/
namespace Stability.WindowCode
open Panel Unary Counter.Print.Ordered PortWalk.Tape
open Stream' (cons)

variable {m : ℕ} {H : Type}

def bit : Bool → Symbol m H
  | false => .left
  | true => .right

theorem bit_inj : Function.Injective (bit (m := m) (H := H)) := by
  intro x y h
  cases x <;> cases y <;> first | rfl | cases h

def splitTape (b : Cells) (h : Fin 3) (l r : Outer m H) : Sheet m H :=
  if h = 0 then (l,cons (bit (b 2)) (cons (bit (b 1)) (cons (bit (b 0)) r)))
  else if h = 1 then (cons (bit (b 2)) l,cons (bit (b 1)) (cons (bit (b 0)) r))
  else (cons (bit (b 1)) (cons (bit (b 2)) l),cons (bit (b 0)) r)

def readBit : Symbol m H → Bool
  | .right => true
  | _ => false

@[simp] theorem read_bit (b : Bool) : readBit (bit (m := m) (H := H) b) = b := by
  cases b <;> rfl

def decodeTape (s : Sheet m H) (i : ℤ) :=
  if i < 0 then readBit (s.1 (-i-1).toNat) else readBit (s.2 i.toNat)

def ext (q : ℕ) (d : Fin 3) (p : ℕ) (s : Sheet m H) : External :=
  (q,decodeTape s,delta d,p)

def encodeTape (m : ℕ) (H : Type) (x : ℤ → Bool) : Sheet m H :=
  (fun i => bit (x (-(i:ℤ)-1)),fun i => bit (x i))

theorem decode_encode (m : ℕ) (H : Type) (x : ℤ → Bool) :
    decodeTape (encodeTape m H x) = x := by
  funext i
  simp only [decodeTape,encodeTape,read_bit]
  split <;> congr 1 <;> omega

theorem sample_split (q : ℕ) (d : Fin 3) (p : ℕ) (b : Cells) (l r : Outer m H) :
    sample (ext q d p (splitTape b 1 l r)) = ((q,b),delta d,p) := by
  refine Prod.ext (Prod.ext rfl (funext ?_)) rfl
  intro k
  fin_cases k
  · exact read_bit (b 0)
  · exact read_bit (b 1)
  · exact read_bit (b 2)

private theorem decode_left (b : Cells) (d : Fin 3) (l r : Outer m H) {i : ℤ}
    (hi : i + delta d < -1) :
    decodeTape (splitTape b d l r) i = readBit (l (-(i + delta d)-2).toNat) := by
  have := delta_bounds d
  rw [decodeTape,ite_eq_left (by omega)]
  have he : (-i-1).toNat = (-(i + delta d)-2).toNat + d.val := by
    unfold delta at *
    omega
  rw [he]
  fin_cases d <;> rfl

private theorem decode_right (b : Cells) (d : Fin 3) (l r : Outer m H) {i : ℤ}
    (hi : 1 < i + delta d) :
    decodeTape (splitTape b d l r) i = readBit (r (i + delta d-2).toNat) := by
  have := delta_bounds d
  rw [decodeTape,ite_eq_right (by omega)]
  have he : i.toNat = (i + delta d-2).toNat + (3-d.val) := by
    unfold delta at *
    omega
  rw [he]
  fin_cases d <;> rfl

theorem decode_slot (b : Cells) (d : Fin 3) (l r : Outer m H) (k : Fin 3) :
    decodeTape (splitTape b d l r) (-delta k - delta d) = b k := by
  fin_cases k <;> fin_cases d <;> exact read_bit _

theorem patch_split (q : ℕ) (d : Fin 3) (p : ℕ) (b : Cells)
    (q' : ℕ) (d' : Fin 3) (p' : ℕ) (b' : Cells) (l r : Outer m H) :
    patch (ext q d p (splitTape b 1 l r)) ((q',b'),delta d',p') =
      ext q' d' p' (splitTape b' d' l r) := by
  refine Prod.ext rfl (Prod.ext (funext ?_) rfl)
  intro i
  change (if -1 ≤ i + delta d' ∧ i + delta d' ≤ 1 then b' (slot (i + delta d'))
    else decodeTape (splitTape b 1 l r) (i + delta d')) =
    decodeTape (splitTape b' d' l r) i
  split
  next h =>
    have he := decode_slot b' d' l r (slot (i + delta d'))
    rw [slot_read h,add_sub_cancel_right] at he
    exact he.symm
  next h =>
    have hz : delta 1 = 0 := rfl
    rcases (show i + delta d' < -1 ∨ 1 < i + delta d' by omega) with hl | hr
    · rw [decode_left b 1 l r (by omega),decode_left b' d' l r hl,hz,add_zero]
    · rw [decode_right b 1 l r (by omega),decode_right b' d' l r hr,hz,add_zero]

private def binary (s : Outer m H) := ∀ i, bit (readBit (s i)) = s i

private theorem binary_cons (b : Bool) {s : Outer m H} (h : binary s) :
    binary (cons (bit b) s) := by
  intro i
  cases i with
  | zero => exact congrArg bit (read_bit b)
  | succ i => exact h i

private theorem encode_decode {s : Sheet m H} (h : binary s.1 ∧ binary s.2) :
    encodeTape m H (decodeTape s) = s := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [encodeTape,decodeTape]
    rw [ite_eq_left (by omega),show (-(-(i:ℤ)-1)-1).toNat = i by omega]
    exact h.1 i
  · simp only [encodeTape,decodeTape]
    rw [ite_eq_right (by omega),Int.toNat_natCast]
    exact h.2 i

private theorem encode_decode_split {l r : Outer m H} (hl : binary l) (hr : binary r)
    (b : Cells) (d : Fin 3) :
    encodeTape m H (decodeTape (splitTape b d l r)) = splitTape b d l r := by
  apply encode_decode
  fin_cases d
  · exact ⟨hl,binary_cons _ (binary_cons _ (binary_cons _ hr))⟩
  · exact ⟨binary_cons _ hl,binary_cons _ (binary_cons _ hr)⟩
  · exact ⟨binary_cons _ (binary_cons _ hl),binary_cons _ hr⟩

theorem encode_split (m : ℕ) (H : Type) (x : External)
    (q' : ℕ) (d' : Fin 3) (p' : ℕ) (b' : Cells) :
    ∃ l r, encodeTape m H x.2.1 = splitTape (sample x).1.2 1 l r ∧
      encodeTape m H (patch x ((q',b'),delta d',p')).2.1 = splitTape b' d' l r := by
  let l : Outer m H := fun i => bit (x.2.1 (-(i:ℤ)-2))
  let r : Outer m H := fun i => bit (x.2.1 (i+2))
  have he : encodeTape m H x.2.1 = splitTape (sample x).1.2 1 l r := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · cases i with
      | zero => rfl
      | succ i =>
        change bit (x.2.1 (-((i+1:ℕ):ℤ)-1)) = bit (x.2.1 (-(i:ℤ)-2))
        exact congrArg bit (congrArg x.2.1 (by omega))
    · match i with
      | 0 | 1 => rfl
      | i+2 => rfl
  refine ⟨l,r,he,?_⟩
  have hx : decodeTape (splitTape (sample x).1.2 1 l r) = x.2.1 := by
    rw [← he,decode_encode]
  have hp := congrArg (fun y : External => y.2.1)
    (patch_split x.1 1 x.2.2.2 (sample x).1.2 q' d' p' b' l r)
  simp only [patch,ext,hx] at hp
  rw [show (patch x ((q',b'),delta d',p')).2.1 = decodeTape (splitTape b' d' l r) from hp]
  apply encode_decode_split
  · intro i
    exact congrArg bit (read_bit _)
  · intro i
    exact congrArg bit (read_bit _)

end Stability.WindowCode
