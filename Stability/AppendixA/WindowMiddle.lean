import Stability.AppendixA.WindowBuild
import Stability.AppendixA.PanelReplay

/-! # Two physical displays between the window conversions

The converter expands the packed word before either display. Its inverse
packs the updated label. A completed run fixes the width and both exterior
words and exposes the index and the padded clock in that order. -/

noncomputable section
namespace Stability.WindowCode
open Unary Counter.Print Wire Panel

def middle (s : System) : Circuit s.m s.H :=
  ((machine s.e).seq ((display s.a false).seq
    ((display s.b true).seq (machine s.d) none) none) none).seq (machine s.e).back none

theorem middle_located (s : System) (i : Bool) : Located (middle s) i := by
  have he := silent_machine s.e
  have hd := silent_machine s.d
  unfold middle
  apply Located.seq _ (he.back.avoids _)
  apply Avoids.located (he.avoids _)
  cases i
  · exact (located _ _).seq ((avoids _ (by decide)).seq (hd.avoids _) (by simp))
  · exact (avoids _ (by decide)).located ((located _ _).seq (hd.avoids _))

private theorem reports {m j T : ℕ} {H : Type} {p a b d q : Log m H}
    (hp : Quiet p) (ha : Shown false j a) (hb : Shown true (j+T) b)
    (hd : Quiet d) (hq : Quiet q) :
    ∃ f g, (p ++ pause none :: (a ++ pause none :: (b ++ pause none :: d))) ++
      pause none :: q = f ++ g ∧ Shown false j f ∧ Shown true (j+T) g := by
  have h : Quiet ([pause none] : Log m H) := (quiet_cons ..).mpr ⟨rfl,by simp [Quiet]⟩
  have h' := ha.before ((quiet_append ..).mpr ⟨hp,h⟩)
  have h'' := ((hb.before h).after ((quiet_cons (pause none) _).mpr ⟨rfl,hd⟩)).after
    ((quiet_cons (pause none) _).mpr ⟨rfl,hq⟩)
  exact ⟨_,_,by simp,h',h''⟩

variable {s : System} {x y k k' : ℕ} {l r l' r' : Outer s.m s.H} {w : Log s.m s.H}

theorem middle_projects (h : (middle s).Exec (sheet x k l r) w (sheet y k' l' r'))
    (hx : x+1 < k) (hy : y+1 < k') :
    k = k' ∧ l = l' ∧ r = r' ∧
      ∃ j n u v, expand x = label j n u ∧ expand y = label j n v ∧
        Ordered.forward (s.p j n) u = some v ∧
        ∃ a b, w = a ++ b ∧ Shown false j a ∧ Shown true (j+Padding.clock s.c j n) b := by
  unfold middle at h
  obtain ⟨_,q,_,rfl,h,hq⟩ := h.cut
  obtain ⟨p,_,_,rfl,hp,h⟩ := h.cut
  obtain ⟨_,cx⟩ := s.convert x
  obtain ⟨_,cy⟩ := s.convert y
  obtain ⟨rfl,hx',sp⟩ := Panel.update hp hx cx
  have sq := (silent_machine s.e).back.quiet hq
  obtain ⟨rfl,hy',_⟩ := Panel.update hq.original hy cy
  obtain ⟨a,_,_,rfl,ha,h⟩ := h.cut
  obtain ⟨b,d,_,rfl,hb,hd⟩ := h.cut
  obtain ⟨rfl,t,z,et,hs⟩ := projects ha hx'
  obtain ⟨_,hg⟩ := s.ready.1 _ _ _ et
  obtain ⟨j,n,u,v,hxu,_,hf⟩ := dispatch_iff.mp hg
  obtain ⟨_,_,_,_,_,_,ea,eb,ed⟩ := s.ready.2 j n u v hf
  rw [← hxu] at ea eb ed
  have sa := hs j (Logical.Run.unique_end s.a.branch s.a.last et ea).2
  obtain ⟨rfl,sb⟩ := computed hb hx' eb
  obtain ⟨he,hv,sd⟩ := Panel.update hd hx' ed
  obtain ⟨hyv,hk,hl,hr⟩ := sheet_unique hy' hv he
  exact ⟨hk.symm,hl.symm,hr.symm,j,n,u,v,hxu,hyv,hf,reports sp sa sb sd sq⟩

/-- The width coefficient leaves room for a unary display of j + T. -/
def System.width (s : System) := s.K+20

/-- Three machine runs, two displays and four unmarked bridges. -/
def System.cost (s : System) := 7*(s.width*(2*s.width+2))+8*s.width+32

theorem System.width_pos (s : System) : 0 < s.width := by unfold width; omega

theorem System.cost_pos (s : System) : 0 < s.cost := by unfold cost; omega

private theorem display_bound {t j k : ℕ} (h : t+(5*j+6) ≤ k) :
    Panel.cost t j k ≤ 2*(k*(2*k+2)+2*k+6)+2 := by
  have := Nat.mul_le_mul_right (2*k+2) h
  unfold Panel.cost
  omega

private theorem total_bound (s : System) (T : ℕ) :
    let k := s.width*(T+1)
    7*(k*(2*k+2))+8*k+32 ≤ s.cost*(T+1)^2 := by
  dsimp only [System.cost]
  ring_nf
  omega

private theorem System.expand_bound (s : System) {x j n : ℕ}
    (h : expand x ≤ capacity s.p j n) :
    x ≤ Padding.clock s.c j n ∧
      ∃ t ≤ s.K*(Padding.clock s.c j n+1),
        s.e.Executes t (start s.m s.H x) (start s.m s.H (expand x)) := by
  simpa only [compress_expand] using s.bounded j n _ h

theorem middle_replay {j n : ℕ} {u v : Ordered.Data}
    (hx : expand x = label j n u) (hy : expand y = label j n v)
    (hf : Ordered.forward (s.p j n) u = some v) (l r : Outer s.m s.H) :
    x+1 < s.width*(Padding.clock s.c j n+1) ∧
    y+1 < s.width*(Padding.clock s.c j n+1) ∧
    ∃ w, w.length ≤ s.cost*(Padding.clock s.c j n+1)^2 ∧
      (middle s).Exec (sheet x (s.width*(Padding.clock s.c j n+1)) l r) w
        (sheet y (s.width*(Padding.clock s.c j n+1)) l r) := by
  obtain ⟨hu,hv,_⟩ := labels_bound s.aligned hf
  rw [← hx] at hu
  rw [← hy] at hv
  obtain ⟨hx₀,tp,htp,ep⟩ := s.expand_bound hu
  obtain ⟨hy₀,tq,htq,eq⟩ := s.expand_bound hv
  obtain ⟨hxu,_,ta,tb,td,ht,ea,eb,ed⟩ := s.ready.2 j n u v hf
  rw [← hx] at hxu ea eb ed
  rw [← hy] at ed
  have hj := Padding.clock_large s.c j n
  set T := Padding.clock s.c j n
  let k := s.width*(T+1)
  have hk : T+2+s.K*(T+1)+(5*(j+T)+6) ≤ k := by
    dsimp only [k,System.width]
    rw [add_mul]
    omega
  obtain ⟨p,hp,rp⟩ := Panel.replace ep (show x+2+tp ≤ k by omega) l r
  obtain ⟨q,hq,rq⟩ := Panel.replace eq (show y+2+tq ≤ k by omega) l r
  obtain ⟨a,ha,ra⟩ := Panel.replay ea (show expand x+2+ta+(5*j+6) ≤ k by omega) l r false
  obtain ⟨b,hb,rb⟩ := Panel.replay eb (show expand x+2+tb+(5*(j+T)+6) ≤ k by omega) l r true
  obtain ⟨d,hd,rd⟩ := Panel.replace ed (show expand x+2+td ≤ k by omega) l r
  refine ⟨show x+1 < k by omega,show y+1 < k by omega,_,?_,
    (rp.seq (ra.seq (rb.seq rd none) none) none).seq rq.back none⟩
  apply le_trans _ (total_bound s T)
  change _ ≤ 7*(k*(2*k+2))+8*k+32
  have hp' := hp.trans (Nat.mul_le_mul_right _ (show tp ≤ k by omega))
  have hq' := hq.trans (Nat.mul_le_mul_right _ (show tq ≤ k by omega))
  have hd' := hd.trans (Nat.mul_le_mul_right _ (show td ≤ k by omega))
  have ha' := ha.trans (display_bound (show ta+(5*j+6) ≤ k by omega))
  have hb' := hb.trans (display_bound (show tb+(5*(j+T)+6) ≤ k by omega))
  simp only [List.length_append,List.length_cons,undo,List.length_map,List.length_reverse]
  omega

end Stability.WindowCode
