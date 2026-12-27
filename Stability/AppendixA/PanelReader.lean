import Stability.AppendixA.PanelColumns
import Stability.AppendixA.WireCompiler

/-! Read the entire header and all spare columns before using a block.
The first gap is temporarily marked so a merge remains reversible. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


abbrev Signal (m : ℕ) (H : Type) := Label (Track m) (Ink H)
abbrev Log (m : ℕ) (H : Type) := Trace (Track m) (Ink H)
abbrev Sheet (m : ℕ) (H : Type) := Tape (Track m) (Ink H)
abbrev Circuit (m : ℕ) (H : Type) := Wire.Block (Track m) (Ink H)

namespace Reader
inductive Phase
  | start | bottom | header | spare | stop
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.start,.bottom,.header,.spare,.stop}, by intro p; cases p <;> simp⟩

variable {m : ℕ} {H : Type}

inductive Edge : Bare Phase (Track m) (Ink H)
  | open : Edge .start (.cross true .left .left) .bottom
  | bottom : Edge .bottom (.cross true (.col floor) (.col floor)) .header
  | unit : Edge .header (.cross true (.col unitCol) (.col unitCol)) .header
  | first : Edge .header (.cross true (.col gap) (.col floor)) .spare
  | more : Edge .spare (.cross true (.col gap) (.col gap)) .spare
  | close : Edge .spare (.cross true .right .right) .stop

def plain (m : ℕ) (H : Type) : Plain Phase (Track m) (Ink H) where
  edge := Edge
  start := .start
  stop := .stop
  first := by intro _ _ h; cases h
  last := by intro _ _ h; cases h
  split := by
    intro p c q d r h k
    obtain ⟨_,_,_,_,hd,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.read (by simp [hd,hd.symm]))
  join := by
    intro p c q d r h k
    obtain ⟨h₁,h₂,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> first
      | exact .inl ⟨rfl,rfl⟩
      | exact .inr (.read (by simp [h₁,h₂,h₁.symm,h₂.symm]))

def read (m : ℕ) (H : Type) := (plain m H).graph
def check (m : ℕ) (H : Type) := (read m H).seq (read m H).back none

theorem silent : Silent (check m H) := (plain m H).silent.seq (plain m H).silent.back

end Reader


end Stability.Panel
