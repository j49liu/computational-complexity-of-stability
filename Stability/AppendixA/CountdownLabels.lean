import Stability.AppendixA.CountdownGraph

/-! The physical read and write labels, with no inspection flags
or state names, suffice to recover the initial header. -/
namespace Stability.Countdown
open Unary Wire Panel


variable {d : Devices} {u v z : Sheet d.m d.H} {w a : Log d.m d.H} {h g : Header}

variable {u' v' : Sheet d.m d.H}

def labels {m : ℕ} {H : Type} (w : Log m H) := w.map Prod.fst

theorem restore {m : ℕ} {H : Type} {w : Log m H} (hq : Quiet w) :
    (labels w).map Wire.step = w := by
  rw [labels,List.map_map]
  apply List.map_congr_left (l := w) (f := Wire.step ∘ Prod.fst) (g := id) (fun c hc => ?_)
    |>.trans (List.map_id _)
  exact Prod.ext rfl (hq c hc).symm

theorem Record.pins (e : Record d u w v h) (f : Record d u' a v' g)
    {s t : List (Transfer.Move (Track d.m) (Ink d.H))}
    (he : labels w ++ s = labels a ++ t) : h = g := by
  obtain ⟨_,_,k,l,r,b,_,_,_,rfl⟩ := e
  obtain ⟨_,_,n,L,R,c,_,_,_,rfl⟩ := f
  have hb := restore (Reader.silent.quiet (Reader.valid (writeCode h) k l r))
  have hc := restore (Reader.silent.quiet (Reader.valid (writeCode g) n L R))
  unfold labels at hb hc
  have hh := congrArg (List.map Wire.step) he
  simp only [labels,List.map_append,hb,hc,List.append_assoc] at hh
  exact write_inj (Reader.reads hh)

theorem determines (e : Record d u w v h) (f : Record d u' a v' g)
    (he : labels w = labels a) : h = g :=
  e.pins f (s := []) (t := []) (by rw [he])


end Stability.Countdown
