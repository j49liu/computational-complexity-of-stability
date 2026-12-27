import Stability.AppendixA.UnaryWindow
import Stability.AppendixA.UnaryRecord

/-! A moving binary window occupies the residue of the packed
unary header modulo 24. The quotient keeps the two indices, the
machine state and the numbered port. -/
noncomputable section
namespace Stability.WindowCode
open Unary Counter.Print Counter.Print.Ordered PortWalk.Tape


abbrev Token := Fin 3 × Cells
abbrev Core := ℕ × ℕ × ℕ × ℕ
abbrev Index := Fin 24

def number : Token ≃ Index := Fintype.equivFinOfCardEq (by simp [Token,Cells])

def join (h : Core) (t : Token) : ℕ := 24*writeCode h + (number t).val
def body (x : ℕ) := Denumerable.ofNat Core (x/24)
def part (x : ℕ) : Token := number.symm (Fin.ofNat 24 x)

@[simp] theorem body_join (h : Core) (t : Token) : body (join h t) = h := by
  rw [body,join,Nat.mul_add_div (by decide : 24 > 0),Nat.div_eq_of_lt (number t).isLt,
    Nat.add_zero,writeCode,Denumerable.ofNat_encode]

@[simp] theorem part_join (h : Core) (t : Token) : part (join h t) = t := by
  have he : Fin.ofNat 24 (24 * writeCode h + (number t).val) = number t := by
    apply Fin.ext
    rw [Fin.ofNat_eq_cast,Fin.val_natCast,Nat.add_comm,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (number t).isLt]
  rw [part,join,he,Equiv.symm_apply_apply]

theorem join_parts (x : ℕ) : join (body x) (part x) = x := by
  rw [join,body,part,Equiv.apply_symm_apply,writeCode,Denumerable.encode_ofNat,Fin.ofNat_eq_cast,Fin.val_natCast]
  omega

def orientation (d : ℤ) : Fin 3 := if d = -1 then 0 else if d = 0 then 1 else 2

@[simp] theorem orientation_delta (k : Fin 3) : orientation (delta k) = k := by
  fin_cases k <;> decide

theorem delta_orientation {d : ℤ} (h : -1 ≤ d ∧ d ≤ 1) : delta (orientation d) = d := by
  obtain ⟨hl,hu⟩ := h
  interval_cases d <;> decide

def core (j n : ℕ) (z : Data) : Core := (j,n,z.1.1,z.2.2)
def token (z : Data) : Token := (orientation z.2.1,z.1.2)
def packed (j n : ℕ) (z : Data) := join (core j n z) (token z)

def record (h : Core) (t : Token) : Data := ((h.2.2.1,t.2),delta t.1,h.2.2.2)
def expand (x : ℕ) :=
  label (body x).1 (body x).2.1 (record (body x) (part x))

def compress (y : ℕ) :=
  let h := (readCode Job y).getD default
  packed h.1 h.2.1 h.2.2

@[simp] theorem compress_label (j n : ℕ) (z : Data) : compress (label j n z) = packed j n z := by
  simp [compress,Unary.label]

theorem expand_packed {j n : ℕ} {z : Data} (h : -1 ≤ z.2.1 ∧ z.2.1 ≤ 1) :
    expand (packed j n z) = label j n z := by
  simp [expand,packed,record,core,token,delta_orientation h]

@[simp] theorem compress_expand (x : ℕ) : compress (expand x) = x := by
  rw [expand,compress_label]
  simp [packed,core,token,record,join_parts]


end Stability.WindowCode
