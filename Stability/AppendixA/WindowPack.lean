import Stability.AppendixA.WindowAcquire
import Stability.AppendixA.WindowStrip

/-! At the common control vertex, the residue and the three cells
must select the same exit. The unused streams agree letter for letter. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


variable {m k : ℕ} {H : Type} [Fintype H] {d : Fin 3} {b : Cells} {c : Core}
  {u v : Sheet m H} {w : Log m H} {h : Fin 3 → Fin 3}

def pack (h : Fin 3 → Fin 3) (m : ℕ) (H : Type) [Fintype H] : Circuit m H :=
  (acquire h m H).connect (strip m H)

theorem pack_silent (h : Fin 3 → Fin 3) : Silent (pack h m H) :=
  Fan.silent_connect _ _

theorem base_room (hk : join c (d,b)+1 < k) : 24*writeCode c+1 < k := by
  unfold join at hk
  omega

theorem pack_run (h : Fin 3 → Fin 3) (hk : join c (d,b)+1 < k) (l r : Outer m H) :
    ∃ w, w.length ≤ 130*(k+1) ∧ (pack h m H).Exec
      (marked d (24*writeCode c) k (splitTape b (h d) l r)) w
      (sheet (join c (d,b)) k l (fillers r)) := by
  obtain ⟨a,ha,ea⟩ := acquire_run h (base_room hk) d b l r
  obtain ⟨z,hz,ez⟩ := strip_run hk l (fillers r)
  refine ⟨_,?_,ea.connect ez⟩
  simp only [List.length_append,List.length_cons,undo,List.length_map,List.length_reverse]
  omega

theorem pack_forward (e : (pack h m H).Exec u w v) :
    ∃ c d b k l r, join c (d,b)+1 < k ∧
      u = marked d (24*writeCode c) k (splitTape b (h d) l r) ∧
      v = sheet (join c (d,b)) k l (fillers r) := by
  obtain ⟨_,_,_,⟨d,b⟩,_,ea,ez⟩ := Fan.connected e
  obtain ⟨x,n,l,r,hx,rfl,rfl⟩ := acquire_forward ea
  obtain ⟨c,K,L,R,hk,rfl,he⟩ := strip_forward ez
  obtain ⟨rfl,rfl,rfl,rfl⟩ := sheet_unique hx (base_room hk) he
  exact ⟨_,_,_,_,_,_,hk,rfl,rfl⟩


end Stability.WindowCode

