import Stability.AppendixA.PanelReplay
import Stability.AppendixA.WindowCode

/-! Add the residue to a multiple of 24 in the unary header.
Only the reverse routine is used on an unchecked computation.
Its input has already been validated and counted. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)


variable {m n x k : ℕ} {H : Type}

namespace Increment
open Logical Unary

inductive Edge : Logical.Graph Bool (Port m) Bit H
  | add : Edge false (.push (.bank false 0) tick) true

def device (m : ℕ) (H : Type) : Device m Bool H where
  edge := Edge
  start := false
  stop := true
  first := by intro _ _ h; cases h
  last := by intro _ _ h; cases h
  branch := by intro _ _ _ _ _ h g; cases h; cases g; exact .inl ⟨rfl,rfl⟩
  merge := by
    intro q c r d s h g
    unfold Rev at h g
    generalize hc : back c = c' at h
    generalize hd : back d = d' at g
    cases h; cases g
    left
    exact ⟨by simpa only [back_back] using congrArg back (hc.trans hd.symm),rfl⟩

theorem run (x : ℕ) : (device m H).Executes 1 (start m H x) (start m H (x+1)) := by
  rw [start_eq,start_eq,show header (x+1) = tick :: header x by rw [header,ticks_cons]; rfl]
  exact .cons .add (push_x tick _ _ _) .nil
end Increment

def addTicks (m : ℕ) (H : Type) : ℕ → Circuit m H
  | 0 => point _ _
  | k+1 => (addTicks m H k).seq (machine (Increment.device m H)) none

theorem add_silent (k : ℕ) : Silent (addTicks m H k) := by
  induction k with
  | zero => exact fun _ _ _ h => False.elim h
  | succ k ih => exact ih.seq (silent_machine _)

theorem add_run (hn : x+k+1 < n) (l r : Outer m H) :
    ∃ w, w.length ≤ k*(2*n+3) ∧ (addTicks m H k).Exec (sheet x n l r) w (sheet (x+k) n l r) := by
  induction k with
  | zero => exact ⟨[],Nat.zero_le _,.nil⟩
  | succ k ih =>
    obtain ⟨a,ha,e⟩ := ih (by omega)
    obtain ⟨b,hb,f⟩ := Panel.replace (Increment.run (x+k)) (show x+k+2+1 ≤ n by omega) l r
    refine ⟨_,?_,e.seq f none⟩
    rw [Nat.succ_mul,List.length_append,List.length_cons]
    omega


end Stability.WindowCode

