import Stability.AppendixA.PanelFrames

/-! The successful outward scan writes the first blank as a marker. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)

variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}


theorem room (h : x+1 < n) : ∃ b : ℕ, n = x+(b+1)+1 := ⟨n-(x+2),by omega⟩

theorem sheet_unique {L R : Outer m H} (hn : x+1 < n) (hk : y+1 < k)
    (he : sheet x n l r = sheet y k L R) : x = y ∧ n = k ∧ l = L ∧ r = R := by
  obtain ⟨a,rfl⟩ := room hn
  obtain ⟨b,rfl⟩ := room hk
  rw [sheet_eq,sheet_eq] at he
  obtain ⟨rfl,h'⟩ := Prod.mk.inj he
  obtain ⟨rfl,rfl,rfl⟩ := fill_unique (cons_inj (cons_inj h').2).2
  exact ⟨rfl,rfl,rfl,rfl⟩

def right (c : Symbol m H) := Wire.step (.cross true c c)
def left (c : Symbol m H) := Wire.step (.cross false c c)

namespace Reader

def flag : Signal m H := Wire.step (.cross true (.col gap) (.col floor))

def rest (k : ℕ) : Log m H :=
  List.replicate k (right (.col gap)) ++ [right .right]

def head (x k : ℕ) : Log m H :=
  List.replicate x (right (.col unitCol)) ++ flag :: rest k

def log (x k : ℕ) : Log m H := right .left :: right (.col floor) :: head x k

abbrev Route (m : ℕ) (H : Type) := Wire.Path (Wire.Erased (Edge (m := m) (H := H)))

theorem blanks (k : ℕ) (l r : Outer m H) :
    ∃ v, Route m H .spare (l,gaps k (cons .right r)) (rest k) .stop v := by
  induction k generalizing l with
  | zero => exact ⟨_,.cons (.mk .close) .right .nil⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih (cons (.col gap) l)
    rw [rest,List.replicate_succ,gaps_succ]
    exact ⟨v,.cons (.mk .more) .right hv⟩

theorem header (x k : ℕ) (l r : Outer m H) :
    ∃ v, Route m H .header (l,fill x (gaps (k+1) (cons .right r))) (head x k) .stop v := by
  induction x generalizing l with
  | zero =>
    obtain ⟨v,hv⟩ := blanks k (cons (.col floor) l) r
    rw [gaps_succ]
    exact ⟨v,.cons (.mk .first) .right hv⟩
  | succ x ih =>
    obtain ⟨v,hv⟩ := ih (cons (.col unitCol) l)
    rw [head,List.replicate_succ,fill_succ]
    exact ⟨v,.cons (.mk .unit) .right hv⟩

theorem sweep (x k : ℕ) (l r : Outer m H) :
    ∃ v, (read m H).Exec (sheet x (x+(k+1)+1) l r) (log x k) v := by
  obtain ⟨v,hv⟩ := header x k (cons (.col floor) (cons .left l)) r
  rw [sheet_eq]
  change ∃ z, Route m H .start _ (log x k) .stop z
  exact ⟨v,.cons (.mk .open) .right (.cons (.mk .bottom) .right hv)⟩

end Reader


end Stability.Panel
