import Stability.AppendixA.WindowCode
import Stability.AppendixA.PanelValidate
import Stability.AppendixA.WireBranchPath

/-! # Selecting the window token on a physical tape

A validation pass checks the whole sheet. The second pass counts unary
columns modulo 24 up to the first gap, then keeps the residue fixed while
returning to the left marker. Neither pass changes the sheet. -/

noncomputable section
namespace Stability.WindowCode
open Panel Transfer Wire
open Stream' (cons)

namespace Selector

inductive Phase
  | start | bottom
  | count (i : Index) | turn (i : Index) | back (i : Index)
  | close (i : Index) | stop (i : Index)
  deriving Fintype

variable {m : ℕ} {H : Type}

inductive Edge : Bare Phase (Track m) (Ink H)
  | open : Edge .start (.cross true .left .left) .bottom
  | floor : Edge .bottom (.cross true (.col Panel.floor) (.col Panel.floor)) (.count 0)
  | unit {i j} (h : i+1 = j) :
      Edge (.count i) (.cross true (.col unitCol) (.col unitCol)) (.count j)
  | first {i} : Edge (.count i) (.cross true (.col gap) (.col gap)) (.turn i)
  | turn {i} : Edge (.turn i) (.cross false (.col gap) (.col gap)) (.back i)
  | back {i} : Edge (.back i) (.cross false (.col unitCol) (.col unitCol)) (.back i)
  | close {i} : Edge (.back i) (.cross false (.col Panel.floor) (.col Panel.floor)) (.close i)
  | stop {i} : Edge (.close i) (.cross false .left .left) (.stop i)

def raw (m : ℕ) (H : Type) : Fan (Track m) (Ink H) Token where
  Q := Phase
  finite := inferInstance
  edge := Erased Edge
  start := .start
  stop := ⟨fun t => .stop (number t),fun _ _ h => number.injective (Phase.stop.inj h)⟩
  first := by rintro _ _ ⟨h⟩; cases h
  last := by rintro t _ _ ⟨h⟩; cases h
  silent := by rintro _ _ _ ⟨_⟩; rfl
  split := by
    rintro _ _ _ _ _ ⟨h⟩ ⟨k⟩
    obtain ⟨hf,_,_,_,hu,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp [hf,hf.symm,hu,hu.symm]; done)
    rename_i e _ f
    exact .inl ⟨rfl,congrArg Phase.count (e.symm.trans f)⟩
  join := by
    rintro _ _ _ _ _ ⟨h⟩ ⟨k⟩
    obtain ⟨hf,_,_,_,hu,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp [hf,hf.symm,hu,hu.symm]; done)
    rename_i e _ f
    exact .inl ⟨rfl,congrArg Phase.count (add_right_cancel (e.trans f.symm))⟩

abbrev Route (m : ℕ) (H : Type) := Wire.Path (Erased (Edge (m := m) (H := H)))

theorem count (y : ℕ) (i : Index) (l r : Outer m H) :
    ∃ w, w.length = 2*y+2 ∧
      Route m H (.count i) (l,fill y (cons (.col gap) r)) w
        (.back (i+Fin.ofNat 24 y)) (l,fill y (cons (.col gap) r)) := by
  induction y generalizing i l with
  | zero =>
    rw [show Fin.ofNat 24 0 = 0 by rfl,add_zero]
    exact ⟨_,rfl,.cons (.mk .first) .right (.cons (.mk .turn) .left .nil)⟩
  | succ y ih =>
    obtain ⟨w,hw,h⟩ := ih (i+1) (cons (.col unitCol) l)
    have hy : Fin.ofNat 24 (y+1) = Fin.ofNat 24 y + 1 := (Fin.ofNat_add y (1 : Index)).symm
    rw [fill_succ,hy,show i+(Fin.ofNat 24 y+1) = i+1+Fin.ofNat 24 y by ac_rfl]
    refine ⟨_,?_,.cons (.mk (.unit rfl)) .right (h.append (.cons (.mk .back) .left .nil))⟩
    simp [hw]
    omega

theorem run {y n : ℕ} (hy : y+1 < n) (l r : Outer m H) :
    ∃ w, w.length = 2*y+6 ∧
      (raw m H).Exec (sheet y n l r) w (part y) (sheet y n l r) := by
  obtain ⟨k,rfl⟩ := room hy
  obtain ⟨w,hw,h⟩ := count y 0 (cons (.col floor) (cons .left l)) (gaps k (cons .right r))
  rw [zero_add] at h
  rw [sheet_eq,gaps_succ]
  change ∃ w, w.length = 2*y+6 ∧ Route m H .start _ w (.stop (number (part y))) _
  rw [part,Equiv.apply_symm_apply]
  refine ⟨_,?_,.cons (.mk .open) .right (.cons (.mk .floor) .right (h.append
    (.cons (.mk .close) .left (.cons (.mk .stop) .left .nil))))⟩
  simp [hw]

def validate (m : ℕ) (H : Type) : Fan (Track m) (Ink H) Unit :=
  Fan.ofBlock (Reader.check m H) Reader.silent

end Selector

def selectToken (m : ℕ) (H : Type) : Fan (Track m) (Ink H) Token :=
  ((Selector.validate m H).thenDo (fun _ => Selector.raw m H)).reindex
    (Equiv.uniqueProd Token Unit).symm

variable {m y n : ℕ} {H : Type}

theorem select_run (hy : y+1 < n) (l r : Outer m H) :
    ∃ w, w.length ≤ 4*n+12 ∧
      (selectToken m H).Exec (sheet y n l r) w (part y) (sheet y n l r) := by
  obtain ⟨a,ha,ea⟩ := Reader.replay hy l r
  obtain ⟨b,hb,eb⟩ := Selector.run hy l r
  change (Selector.validate m H).Exec _ _ () _ at ea
  refine ⟨_,?_,ea.next (q := fun _ => Selector.raw m H) eb⟩
  rw [List.length_append,List.length_cons,ha,hb]
  omega

theorem select_forward {u v : Sheet m H} {w : Log m H} {t : Token}
    (h : (selectToken m H).Exec u w t v) :
    ∃ y n l r, y+1 < n ∧ u = sheet y n l r ∧ t = part y ∧ v = u := by
  change ((Selector.validate m H).thenDo (fun _ => Selector.raw m H)).Exec u w ((),t) v at h
  obtain ⟨a,b,_,_,ha,hb⟩ := h.cut
  obtain ⟨y,k,l,r,rfl,_,rfl⟩ := Reader.forward ha
  have hy : y+1 < y+(k+1)+1 := by omega
  obtain ⟨_,_,hr⟩ := Selector.run hy l r
  obtain ⟨ht,_,hv⟩ := hb.unique hr
  exact ⟨y,_,l,r,hy,rfl,ht,hv⟩

end Stability.WindowCode
