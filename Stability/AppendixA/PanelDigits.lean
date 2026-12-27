import Stability.AppendixA.PanelSweepRun
import Stability.Section04.Fresh
import Stability.AppendixA.TransferPorts

/-! The trace of unmatched writes. The physical cut has the right
stream on side true. We number this side's sentinel one and the other
sentinel two, in the order of the two code coordinates. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


variable {m k n x y j b : ℕ} {H : Type} {w a : Log m H}
  (f : Symbol m H → Stack.Letter b) (s : Stack.Memory)

def moves (w : Log m H) := w.map fun c => moveCode f c.1
def emit (w : Log m H) := (moves f w).foldl Stack.update s
def numeral (c : Symbol m H) := Stack.digit (f c)
def digit (c : Column m H) := numeral f (.col c)
def Numbered (f : Symbol m H → Stack.Letter b) := digit f gap = 1 ∧ digit f mark = 2

@[simp] theorem moves_append (w v : Log m H) :
    moves f (w ++ v) = moves f w ++ moves f v := List.map_append

theorem emit_append (w v : Log m H) :
    emit f s (w ++ v) = emit f (emit f s w) v := by
  rw [emit,moves_append,List.foldl_append]
  rfl

theorem emit_pause (e : Option Bool) (w : Log m H) :
    emit f s (pause e :: w) = emit f s w := rfl

namespace Sweep

theorem pass_left (xs : List (Column m H)) :
    emit f s (pass xs) false = xs.reverse.map (digit f) ++ s false := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    change emit f (Stack.update s (.cross true (f (.col c)) (f (.col c)))) (pass xs) false = _
    rw [ih,List.reverse_cons,List.map_append,List.append_assoc]
    rfl

theorem back_right (xs : List (Column m H)) :
    emit f s (back xs) true = xs.reverse.map (digit f) ++ s true := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih =>
    change emit f (Stack.update s (.cross false (f (.col c)) (f (.col c)))) (back xs) true = _
    rw [ih,List.reverse_cons,List.map_append,List.append_assoc]
    rfl

theorem back_left (xs : List (Column m H)) :
    emit f s (back xs) false = (s false).drop xs.length := by
  induction xs generalizing s with
  | nil => simp [back,emit,moves]
  | cons c xs ih =>
    change emit f (Stack.update s (.cross false (f (.col c)) (f (.col c)))) (back xs) false = _
    rw [ih,List.length_cons]
    change (s false).tail.drop xs.length = _
    rw [← List.drop_one,List.drop_drop,Nat.add_comm]

theorem code_right (j : ℕ) :
    emit f s (code j) true = List.replicate j (digit f unitCol) ++ digit f gap :: s true := by
  cases j with
  | zero => rfl
  | succ j =>
    change emit f (Stack.update s (.cross false (f (.col unitCol)) (f (.col gap))))
      (back (List.replicate j unitCol) ++ [send mark unitCol]) true = _
    rw [emit_append]
    change digit f unitCol :: emit f _ (back _) true = _
    rw [back_right,List.reverse_replicate,List.map_replicate,List.replicate_succ]
    rfl

theorem code_left (j : ℕ) :
    emit f s (code j) false = (s false).drop (j+1) := by
  cases j with
  | zero => exact List.drop_one.symm
  | succ j =>
    change emit f (Stack.update s (.cross false (f (.col unitCol)) (f (.col gap))))
      (back (List.replicate j unitCol) ++ [send mark unitCol]) false = _
    rw [emit_append]
    change (emit f _ (back _) false).tail = _
    rw [back_left,List.length_replicate,← List.drop_one,List.drop_drop]
    change (s false).tail.drop _ = _
    rw [← List.drop_one,List.drop_drop,Nat.add_comm]

end Sweep


end Stability.Panel
