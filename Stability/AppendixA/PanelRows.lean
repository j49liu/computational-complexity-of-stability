import Stability.AppendixA.PanelPrepare
import Stability.AppendixA.TransferDecodeStore

/-! Which columns occur in a unary frame. The first column contains
all bottom markers. Only one track above this column is occupied. -/
namespace Stability.Panel
open Logical Unary


abbrev Track (m : ℕ) := Option (Port m)
abbrev Ink (H : Type) := Bit ⊕ H
abbrev Column (m : ℕ) (H : Type) := Transfer.Col (Track m) (Ink H)
abbrev Symbol (m : ℕ) (H : Type) := Transfer.Letter (Track m) (Ink H)
abbrev Outer (m : ℕ) (H : Type) := Transfer.Word (Track m) (Ink H)

variable {m : ℕ} {H : Type}

def floor : Column m H
  | some (.bank _ _) => some (.inl none)
  | _ => none

def entry (a : Option Bit) : Column m H := fun i =>
  if i = some (.bank false 0) then a.map .inl else none

def cell (b : Bit) : Column m H := entry (some b)
def gap : Column m H := entry none
def unitCol : Column m H := cell tick
def mark : Column m H := cell none

theorem distinct :
    (floor : Column m H) ≠ unitCol ∧ (floor : Column m H) ≠ gap ∧
    (mark : Column m H) ≠ gap ∧ (mark : Column m H) ≠ unitCol ∧ (unitCol : Column m H) ≠ gap ∧
    (floor : Column m H) ≠ mark := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro e
  all_goals first
    | (have h := congrFun e (some (.bank true 0))
       simp [floor,entry,cell,mark,unitCol,gap] at h
       done)
    | (have h := congrFun e (some (.bank false 0))
       simp [entry,cell,mark,unitCol,gap,tick] at h)

def block (m : ℕ) (H : Type) (w : List Bit) :=
  mem m H (w.reverse ++ [none]) [none] []

theorem floor_eq (w : List Bit) :
    Transfer.row (Transfer.tracks (block m H w)) 0 = floor := by
  funext i
  cases i with
  | none => rfl
  | some z =>
    cases z with
    | temp => rfl
    | bank b j =>
      cases b <;> by_cases h : j = 0 <;>
        simp [Transfer.row,Transfer.tracks,block,mem,Logical.pack,bundle,floor,h]

theorem entry_eq (w : List Bit) (i : ℕ) :
    Transfer.row (Transfer.tracks (block m H w)) (i+1) = entry w[i]? := by
  funext k
  cases k with
  | none => simp [Transfer.row,Transfer.tracks,block,mem,entry]
  | some z =>
    cases z with
    | temp => simp [Transfer.row,Transfer.tracks,block,mem,Logical.pack,entry]
    | bank b j =>
      cases b <;> by_cases h : j = 0 <;>
        simp [Transfer.row,Transfer.tracks,block,mem,Logical.pack,bundle,entry,h]


end Stability.Panel
