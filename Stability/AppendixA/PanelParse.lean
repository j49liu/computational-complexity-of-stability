import Stability.AppendixA.PanelOutward

/-! The outward scan cannot reach the exit on a missing end marker,
a malformed interior column or a frame without a spare cell. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Reader
variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

theorem parse_spare (h : Route m H .spare u w .stop v) :
    ∃ k r, u.2 = gaps k (cons .right r) := by
  induction w generalizing u with
  | nil => cases h
  | cons _ _ ih =>
    cases h with
    | cons e a h =>
      cases e with
      | mk e =>
        cases e with
        | more =>
          cases a
          obtain ⟨k,r,hk⟩ := ih h
          exact ⟨k+1,r,by rw [gaps_succ]; exact congrArg (cons _) hk⟩
        | close =>
          cases a
          exact ⟨0,_,rfl⟩

theorem parse_header (h : Route m H .header u w .stop v) :
    ∃ x k r, u.2 = fill x (gaps (k+1) (cons .right r)) := by
  induction w generalizing u with
  | nil => cases h
  | cons _ _ ih =>
    cases h with
    | cons e a h =>
      cases e with
      | mk e =>
        cases e with
        | unit =>
          cases a
          obtain ⟨x,k,r,hk⟩ := ih h
          exact ⟨x+1,k,r,by rw [fill_succ]; exact congrArg (cons _) hk⟩
        | first =>
          cases a
          obtain ⟨k,r,hk⟩ := parse_spare h
          exact ⟨0,k,r,by rw [gaps_succ]; exact congrArg (cons _) hk⟩

theorem parse_bottom (h : Route m H .bottom u w .stop v) :
    ∃ x k r, u.2 = cons (.col floor) (fill x (gaps (k+1) (cons .right r))) := by
  cases h with
  | cons e a h =>
    cases e with
    | mk e =>
      cases e
      cases a
      obtain ⟨x,k,r,hk⟩ := parse_header h
      exact ⟨x,k,r,congrArg (cons _) hk⟩

theorem parse (h : (read m H).Exec u w v) :
    ∃ x k l r, u = sheet x (x+(k+1)+1) l r ∧ w = log x k := by
  have hs : ∃ x k l r, u = sheet x (x+(k+1)+1) l r := by
    change Route m H .start u w .stop v at h
    cases h with
    | cons e a h =>
      cases e with
      | mk e =>
        cases e
        cases a
        obtain ⟨x,k,r,hk⟩ := parse_bottom h
        exact ⟨x,k,_,r,by rw [sheet_eq]; exact Prod.ext rfl (congrArg (cons _) hk)⟩
  obtain ⟨x,k,l,r,rfl⟩ := hs
  obtain ⟨_,h'⟩ := sweep x k l r
  exact ⟨x,k,l,r,rfl,(h.unique h').1⟩

end Reader


end Stability.Panel

