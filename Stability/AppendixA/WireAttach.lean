import Stability.AppendixA.WireLinkPath

/-! A silent subroutine at each exit keeps its exit label. -/
namespace Stability.Wire
open Transfer


namespace Fan
variable {I A S : Type} [Fintype S] {x y z : Tape I A} {s : S} {w a : Trace I A}
  {p : Fan I A S} {b : S → Block I A} {hs : ∀ s, Silent (b s)}

def attach (p : Fan I A S) (b : S → Block I A) (hs : ∀ s, Silent (b s)) : Fan I A S :=
  (p.thenDo fun s => ofBlock (b s) (hs s)).reindex
    ⟨fun s => (s,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩

theorem Exec.attach (h : p.Exec x w s y) (k : (b s).Exec y a z)
    (hs : ∀ s, Silent (b s)) :
    (p.attach b hs).Exec x (w ++ pause none :: a) s z :=
  h.next (q := fun s => ofBlock (b s) (hs s)) (i := ()) k

theorem Exec.detach (h : (p.attach b hs).Exec x w s y) :
    ∃ a d z, w = a ++ pause none :: d ∧ p.Exec x a s z ∧ (b s).Exec z d y :=
  Exec.cut (p := p) (q := fun s => ofBlock (b s) (hs s)) (s := s) (i := ()) h

end Fan


end Stability.Wire

