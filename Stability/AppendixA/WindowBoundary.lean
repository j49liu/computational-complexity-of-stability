import Stability.AppendixA.WindowPack
import Stability.AppendixA.WindowMiddle

/-! Physical boundaries need not be wholly binary. Decode every
exterior letter consistently and require the scan to verify the
three letters used by the current transition. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


variable {m k j n : ℕ} {H : Type} {s : System} {u : Sheet m H} {x y : Boundary}

def unpack (c : Core) (d : Fin 3) (a : Sheet m H) : Boundary :=
  (c.1,c.2.1,ext c.2.2.1 d c.2.2.2 a)

def Encodes (u : Sheet m H) (x : Boundary) : Prop :=
  ∃ c d k a, 24*writeCode c+1 < k ∧
    u = marked d (24*writeCode c) k a ∧ x = unpack c d a

theorem Encodes.unique (hx : Encodes u x) (hy : Encodes u y) : x = y := by
  obtain ⟨c,d,k,a,h,rfl,rfl⟩ := hx
  obtain ⟨c',d',k',a',h',e,rfl⟩ := hy
  obtain ⟨rfl,he,_,rfl⟩ := marked_inj h h' e
  obtain rfl : c = c' := write_inj (by omega)
  rfl

theorem read_join {c : Core} {d : Fin 3} {b : Cells} {v : Data}
    (h : expand (join c (d,b)) = label j n v) :
    c.1 = j ∧ c.2.1 = n ∧ ((c.2.2.1,b),PortWalk.Tape.delta d,c.2.2.2) = v := by
  rw [expand,body_join,part_join] at h
  have e : ((c.1,c.2.1,record c (d,b)) : Job) = (j,n,v) := write_inj h
  exact (Prod.mk.inj e).imp_right Prod.mk.inj

theorem translate {c g : Core} {d f : Fin 3} {b a : Cells} {v z : Data}
    (hx : expand (join c (d,b)) = label j n v)
    (hy : expand (join g (f,a)) = label j n z)
    (hf : Ordered.forward (s.p j n) v = some z) (l r : Outer m H) :
    c.1 = j ∧ c.2.1 = n ∧ ∃ t, Unary.Epoch (Unary.program s.a s.b s.d)
      (unpack c d (splitTape b 1 l r)) (unpack g f (splitTape a f l r)) t := by
  obtain ⟨rfl,rfl,rfl⟩ := read_join hx
  obtain ⟨hj,hn,rfl⟩ := read_join hy
  obtain ⟨t,he⟩ := (s.ready.accepts _ _ _ _).mpr hf
  refine ⟨rfl,rfl,t,((g.2.2.1,a),PortWalk.Tape.delta f,g.2.2.2),?_,(patch_split ..).symm⟩
  simp only [enter,unpack,sample_split,hj,hn]
  exact he


end Stability.WindowCode

