import Stability.AppendixA.WindowMiddle
import Stability.AppendixA.WindowTape

/-! # Packing one logical epoch for physical replay

The ordered machine bounds both displacements. Encoding the old and new
logical tapes then gives the same two exterior streams, with the updated
window split at the new head position. -/

noncomputable section
namespace Stability.WindowCode
open Panel Unary Counter.Print

def info (x : Boundary) : Core := (x.1,x.2.1,x.2.2.1,x.2.2.2.2.2)
def dir (x : Boundary) := orientation x.2.2.2.2.1

private theorem direction_bounds {s : System} {j n : ℕ} {x : External} {v : Ordered.Data}
    (h : Ordered.forward (s.p j n) (sample x) = some v) :
    (-1 ≤ (sample x).2.1 ∧ (sample x).2.1 ≤ 1) ∧ (-1 ≤ v.2.1 ∧ v.2.1 ≤ 1) := by
  obtain ⟨N,M,hm⟩ := s.aligned j n
  rw [hm] at h
  obtain ⟨a,i,b,k,hx,_,hy⟩ := local_step M h
  constructor
  · rw [hx]
    exact Ordered.output_range M a i
  change -1 ≤ (patch x v).2.2.1 ∧ (patch x v).2.2.1 ≤ 1
  rw [hy]
  exact Ordered.output_range M b k

theorem logical_lift {s : System} {x y : Boundary} {t : ℕ}
    (he : Epoch (Unary.program s.a s.b s.d) x y t) :
    ∃ (b b' : Ordered.Cells) (l r : Outer s.m s.H) (u v : Ordered.Data),
      encodeTape s.m s.H x.2.2.2.1 = splitTape b 1 l r ∧
      encodeTape s.m s.H y.2.2.2.1 = splitTape b' (dir y) l r ∧
      expand (join (info x) (dir x,b)) = label x.1 x.2.1 u ∧
      expand (join (info y) (dir y,b')) = label x.1 x.2.1 v ∧
      Ordered.forward (s.p x.1 x.2.1) u = some v := by
  rcases x with ⟨j,n,x⟩
  rcases y with ⟨j',n',y⟩
  obtain ⟨rfl,rfl,v,hf,rfl,_⟩ := s.ready.epoch he
  obtain ⟨hx,hv⟩ := direction_bounds (s := s) (j := j) (n := n) (x := x) hf
  obtain ⟨l,r,hl,hr⟩ := encode_split s.m s.H x v.1.1 (orientation v.2.1) v.2.2 v.1.2
  rw [delta_orientation hv] at hr
  exact ⟨(sample x).1.2,v.1.2,l,r,sample x,v,hl,hr,expand_packed (j := j) (n := n) (z := sample x) hx,
    expand_packed (j := j) (n := n) (z := v) hv,hf⟩

end Stability.WindowCode
