import Stability.AppendixA.WindowBoundary

/-! One fixed finite graph. The initial packing puts the old head at
the middle cell. The final unpacking cuts the new tape at the new head. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)
open Unary Counter.Print Counter.Print.Ordered


def graph (s : System) : Circuit s.m s.H :=
  (pack (fun _ => 1) s.m s.H).seq ((middle s).seq (pack id s.m s.H).back none) none

theorem inspection (s : System) (i : Bool) : Located (graph s) i :=
  ((pack_silent _).avoids _).located
    ((middle_located s i).seq ((pack_silent _).back.avoids _))

def Reports (s : System) (w : Log s.m s.H) (j n : ℕ) :=
  ∃ a b, w = a ++ b ∧ Shown false j a ∧ Shown true (j+Padding.clock s.c j n) b

variable {s : System} {u v : Sheet s.m s.H} {w : Log s.m s.H}

theorem Reports.extend {j n : ℕ} {p q : Log s.m s.H}
    (h : Reports s w j n) (hp : Quiet p) (hq : Quiet q) :
    Reports s (p ++ pause none :: (w ++ pause none :: q)) j n := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h
  have h₀ : Quiet ([pause none] : Log s.m s.H) := (quiet_cons ..).mpr ⟨rfl,by simp [Quiet]⟩
  exact ⟨_,_,by simp,ha.before ((quiet_append ..).mpr ⟨hp,h₀⟩),
    hb.after ((quiet_cons (pause none) _).mpr ⟨rfl,hq⟩)⟩

theorem forward (e : Wire.Epoch (graph s) u w v) :
    ∃ x y, Encodes u x ∧ Encodes v y ∧ Reports s w x.1 x.2.1 ∧
      ∃ t, Unary.Epoch (Unary.program s.a s.b s.d) x y t := by
  replace e := epoch_iff.mp e
  unfold graph at e
  obtain ⟨p,_,_,rfl,ep,e⟩ := e.cut
  obtain ⟨_,q,_,rfl,em,eq⟩ := e.cut
  have hp := (pack_silent _).quiet ep
  have hq := (pack_silent _).back.quiet eq
  obtain ⟨c,d,b,k,l,r,hx,rfl,rfl⟩ := pack_forward ep
  obtain ⟨g,f,a,k',l',r',hy,rfl,rfl⟩ := pack_forward eq.original
  obtain ⟨rfl,rfl,hr,j,n,z,t,hu,hv,hf,hs⟩ := middle_projects em hx hy
  obtain rfl := (cons_inj (cons_inj (cons_inj hr).2).2).2
  obtain ⟨rfl,rfl,ht⟩ := translate hu hv hf l r
  exact ⟨_,_,⟨_,_,_,_,base_room hx,rfl,rfl⟩,⟨_,_,_,_,base_room hy,rfl,rfl⟩,
    Reports.extend hs hp hq,ht⟩


end Stability.WindowCode

