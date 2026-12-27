import Stability.AppendixA.PanelCells

/-! The two copying loops take five logical operations per displayed letter. -/
namespace Stability.Panel
open Logical Unary


variable {m : ℕ} {H : Type}

theorem ticks_cons (j : ℕ) : ticks (j+1) = tick :: ticks j := List.replicate_succ

theorem ticks_tail (j : ℕ) (u : List Bit) :
    ticks (j+1) ++ u = ticks j ++ tick :: u := by
  simp [ticks,List.replicate_succ']

theorem first_loop (u w : List Bit) (j : ℕ) :
    Run Edge (3*j) .first (mem m H u (header j) w)
      .first (mem m H (ticks j ++ u) [none] (ticks j ++ w)) := by
  induction j generalizing u w with
  | zero => exact .nil
  | succ j ih =>
    rw [ticks_tail,ticks_tail,show header (j+1) = tick :: header j by rw [header,ticks_cons]; rfl,
      Nat.mul_succ]
    exact .cons .read (push_y tick _ _ _) (.cons .put (push_x tick _ _ _)
      (.cons .stash (push_temp tick _ _ _) (ih _ _)))

theorem second_loop (u : List Bit) (j : ℕ) :
    Run Edge (2*j) .second (mem m H u [] (header j))
      .second (mem m H (ticks j ++ u) [] [none]) := by
  induction j generalizing u with
  | zero => exact .nil
  | succ j ih =>
    rw [ticks_tail,show header (j+1) = tick :: header j by rw [header,ticks_cons]; rfl,
      Nat.mul_succ]
    exact .cons .take (push_temp tick _ _ _) (.cons .copy (push_x tick _ _ _) (ih _))

theorem prepares (x j : ℕ) :
    (prepare m H).Executes (5*j+6) (visible m H x j) (mem m H (pair x j) [none] []) := by
  rw [visible_eq,pair,show 5*j+6 = (2+(2*j)+1+1+3*j)+1+1 by omega]
  have h := first_loop (m := m) (H := H) (none :: header x) [none] j
  have k := second_loop (m := m) (H := H) (none :: (ticks j ++ none :: header x)) j
  have e := k.append (.cons .clear (push_temp none _ _ _)
    (.cons .base (push_y none _ _ _) .nil))
  exact .cons .left (push_x none _ _ _) (.cons .mark (push_temp none _ _ _)
    (h.append (.cons .turn (push_y none _ _ _) (.cons .tag (push_x none _ _ _) e))))


end Stability.Panel

