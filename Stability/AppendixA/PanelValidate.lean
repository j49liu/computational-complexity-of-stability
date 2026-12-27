import Stability.AppendixA.PanelParse

/-! A prefix of the transfer labels determines the full initial header.
The check restores both exterior streams and the complete work area. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Reader
variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

def record (x k : ℕ) : Log m H := log x k ++ pause none :: undo (log x k)

theorem record_length (m x k : ℕ) (H : Type) :
    (record (m := m) (H := H) x k).length = 2*(x+(k+1)+1)+5 := by
  simp [record,log,head,rest,undo]
  omega

theorem valid (x k : ℕ) (l r : Outer m H) :
    (check m H).Exec (sheet x (x+(k+1)+1) l r) (record x k) (sheet x (x+(k+1)+1) l r) := by
  obtain ⟨_,h⟩ := sweep x k l r
  exact h.seq h.back none

theorem forward (h : (check m H).Exec u w v) :
    ∃ x k l r, u = sheet x (x+(k+1)+1) l r ∧ w = record x k ∧ v = u := by
  obtain ⟨_,_,_,_,h₁,_⟩ := Wire.Block.Exec.cut (p := read m H) (q := (read m H).back) h
  obtain ⟨x,k,l,r,rfl,_⟩ := parse h₁
  exact ⟨x,k,l,r,rfl,h.unique (valid x k l r)⟩

theorem replay (hn : x+1 < n) (l r : Outer m H) :
    ∃ a, a.length = 2*n+5 ∧ (check m H).Exec (sheet x n l r) a (sheet x n l r) := by
  obtain ⟨k,rfl⟩ := room hn
  exact ⟨_,record_length ..,valid x k l r⟩

theorem determines {b : Log m H} (h : log x k ++ a = log y n ++ b) : x = y := by
  have hd := (distinct (m := m) (H := H)).2.2.2.2.1
  have ha : right (.col unitCol) ≠ (flag : Signal m H) :=
    fun he => hd (Letter.col.inj (Move.cross.inj (congrArg Prod.fst he)).2.1)
  simp only [log,List.cons_append,List.cons.injEq,true_and] at h
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rfl
    | succ y => simp [head,List.replicate_succ,ha.symm] at h
  | succ x ih =>
    cases y with
    | zero => simp [head,List.replicate_succ,ha] at h
    | succ y =>
      simp only [head,List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at h
      exact congrArg Nat.succ (ih h)

theorem reads {b : Log m H} (h : record x k ++ a = record y n ++ b) : x = y := by
  simp only [record,List.append_assoc] at h
  exact determines h

end Reader


end Stability.Panel

