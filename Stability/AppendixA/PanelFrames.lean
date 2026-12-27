import Stability.AppendixA.PanelReader

/-! Headers use a single unary track. The terminating marker
determines the capacity independently of either exterior stream. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

def sheet (x n : ℕ) (l r : Outer m H) := store (Unary.start m H x) n l r

def fill (x : ℕ) (r : Outer m H) : Outer m H := front (List.replicate x unitCol) r
def gaps (k : ℕ) (r : Outer m H) : Outer m H := front (List.replicate k gap) r

theorem fill_succ : fill (x+1) r = cons (.col unitCol) (fill x r) := by
  rw [fill,List.replicate_succ,front]; rfl

theorem gaps_succ : gaps (k+1) r = cons (.col gap) (gaps k r) := by
  rw [gaps,List.replicate_succ,front]; rfl

theorem sheet_eq :
    sheet x (x+k+1) l r = (l,cons .left (cons (.col floor) (fill x (gaps k (cons .right r))))) := by
  have h : Transfer.columns (tracks (Unary.start m H x)) (x+k+1) =
      floor :: (List.replicate x unitCol ++ List.replicate k gap) := by
    simpa only [start_block,ticks,List.length_replicate,List.map_replicate,unitCol] using
      block_columns (m := m) (H := H) (ticks x) k
  rw [sheet,store,h,frame,front,front_append]
  rfl

theorem cons_inj {b d : Symbol m H} (h : cons b l = cons d r) : b = d ∧ l = r :=
  ⟨congrFun h 0,funext fun i => congrFun h (i+1)⟩

theorem spare_unique {s : Outer m H}
    (h : gaps n (cons .right r) = gaps k (cons .right s)) : n = k ∧ r = s := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨rfl,(cons_inj h).2⟩
    | succ k => rw [gaps_succ] at h; cases (cons_inj h).1
  | succ n ih =>
    rw [gaps_succ] at h
    cases k with
    | zero => cases (cons_inj h).1
    | succ k =>
      rw [gaps_succ] at h
      obtain ⟨rfl,rfl⟩ := ih (cons_inj h).2
      exact ⟨rfl,rfl⟩

theorem fill_unique {s : Outer m H}
    (h : fill x (gaps (n+1) (cons .right r)) = fill y (gaps (k+1) (cons .right s))) :
    x = y ∧ n = k ∧ r = s := by
  have hd := (distinct (m := m) (H := H)).2.2.2.2.1
  induction x generalizing y with
  | zero =>
    cases y with
    | zero =>
      obtain ⟨he,hs⟩ := spare_unique (k := k+1) (n := n+1) h
      exact ⟨rfl,Nat.succ.inj he,hs⟩
    | succ y =>
      rw [fill_succ,gaps_succ] at h
      exact (hd (Letter.col.inj (cons_inj h).1.symm)).elim
  | succ x ih =>
    rw [fill_succ] at h
    cases y with
    | zero =>
      rw [gaps_succ (k := k)] at h
      exact (hd (Letter.col.inj (cons_inj h).1)).elim
    | succ y =>
      rw [fill_succ] at h
      obtain ⟨rfl,h'⟩ := ih (cons_inj h).2
      exact ⟨rfl,h'⟩


end Stability.Panel

