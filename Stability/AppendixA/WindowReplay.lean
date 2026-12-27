import Stability.AppendixA.WindowGraph
import Stability.AppendixA.WindowLift

/-! The same capacity works at every boundary of a two-sided
computation. The cost below includes the final success edge. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


def image (s : System) (k : ℕ) (x : Boundary) : Sheet s.m s.H :=
  marked (dir x) (24*writeCode (info x)) k (encodeTape s.m s.H x.2.2.2.1)

def System.bound (s : System) := s.cost+260*s.width+263

private theorem total (s : System) (T a b d : ℕ)
    (ha : a ≤ 130*(s.width*(T+1)+1))
    (hb : b ≤ s.cost*(T+1)^2) (hd : d ≤ 130*(s.width*(T+1)+1)) :
    a + (b + (d+1) + 1) + 1 ≤ s.bound*(T+1)^2 := by
  have ht : T+1 ≤ (T+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hw := Nat.mul_le_mul_left s.width ht
  rw [System.bound,add_mul,add_mul,mul_assoc 260]
  omega

variable {s : System} {x y : Boundary} {t k : ℕ}

theorem image_indices {z : Boundary} (hx : 24*writeCode (info x)+1 < k)
    (he : Encodes (image s k x) z) : z.1 = x.1 ∧ z.2.1 = x.2.1 := by
  obtain ⟨c,d,N,a,hk,ha,rfl⟩ := he
  obtain ⟨_,h,_,_⟩ := marked_inj hx hk ha
  obtain rfl : info x = c := write_inj (by omega)
  exact ⟨rfl,rfl⟩

theorem replay (he : Unary.Epoch (Unary.program s.a s.b s.d) x y t) :
    let T := Padding.clock s.c x.1 x.2.1
    let k := s.width*(T+1)
    ∃ w, w.length+1 ≤ s.bound*(T+1)^2 ∧
      Wire.Epoch (graph s) (image s k x) w (image s k y) ∧ Reports s w x.1 x.2.1 := by
  obtain ⟨b,a,l,r,u,v,hx,hy,h₁,h₂,hf⟩ := logical_lift he
  obtain ⟨hk,hk',p,hp,ep⟩ := middle_replay h₁ h₂ hf l (fillers r)
  obtain ⟨q,hq,eq⟩ := pack_run (fun _ => 1) hk l r
  obtain ⟨z,hz,ez⟩ := pack_run id hk' l r
  intro T k
  let w := q ++ pause none :: (p ++ pause none :: undo z)
  have e : Wire.Epoch (graph s) (image s k x) w (image s k y) := by
    rw [epoch_iff,image,image,hx,hy]
    exact eq.seq (ep.seq ez.back none) none
  obtain ⟨X,_,hX,_,hr,_⟩ := forward e
  obtain ⟨hj,hn⟩ := image_indices (base_room hk) hX
  rw [hj,hn] at hr
  refine ⟨w,?_,e,hr⟩
  simp only [w,List.length_append,List.length_cons,undo,List.length_map,List.length_reverse]
  exact total _ _ _ _ _ hq hp hz


end Stability.WindowCode

