import Stability.AppendixA.WindowTape
import Stability.AppendixA.PanelValidate
import Stability.AppendixA.WireAttach

/-! Store the direction at the left delimiter. Reading this delimiter
normalizes it to the fixed symbol expected by the frame checker. -/
noncomputable section
namespace Stability.WindowCode
open Wire Panel Transfer
open Stream' (cons)


variable {m x y n k : ℕ} {H : Type} {d f : Fin 3} {l r : Outer m H}
  {u v : Sheet m H} {w : Log m H}

def banner : Fin 3 → Symbol m H := ![.left,.right,.col gap]

theorem banner_inj : Function.Injective (banner (m := m) (H := H)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

def marked (d : Fin 3) (x n : ℕ) (s : Sheet m H) : Sheet m H :=
  (s.1,cons (banner d) (front (Transfer.columns (tracks (Unary.start m H x)) n) (cons .right s.2)))

theorem marked_inj (hx : x+1 < n) (hy : y+1 < k)
    (he : marked d x n u = marked f y k v) :
    d = f ∧ x = y ∧ n = k ∧ u = v := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj he
  obtain ⟨hd,hh⟩ := cons_inj hr
  obtain ⟨rfl,rfl,_,h⟩ := sheet_unique hx hy (l := u.1) (r := u.2) (L := v.1) (R := v.2)
    (Prod.ext hl (congrArg (cons _) hh))
  exact ⟨banner_inj hd,rfl,rfl,Prod.ext hl h⟩

namespace Mark
inductive Phase
  | init | read (d : Fin 3) | done (d : Fin 3)
  deriving Fintype

inductive Edge : Bare Phase (Track m) (Ink H)
  | get (d : Fin 3) : Edge .init (.cross true (banner d) .left) (.read d)
  | put (d : Fin 3) : Edge (.read d) (.cross false .left .left) (.done d)

def read (m : ℕ) (H : Type) : Fan (Track m) (Ink H) (Fin 3) where
  Q := Phase
  finite := inferInstance
  edge := Wire.Erased Edge
  start := .init
  stop := ⟨.done,fun _ _ => Phase.done.inj⟩
  first := by rintro _ _ ⟨e⟩; cases e
  last := by rintro _ _ _ ⟨e⟩; cases e
  split := by
    rintro _ _ _ _ _ ⟨e⟩ ⟨g⟩
    cases e <;> cases g <;> try exact .inl ⟨rfl,rfl⟩
    rename_i i j
    by_cases h : i = j
    · subst i; exact .inl ⟨rfl,rfl⟩
    exact .inr (.read (fun h' => h (banner_inj h')))
  join := by
    rintro _ _ _ _ _ ⟨e⟩ ⟨g⟩
    cases e <;> cases g <;> exact .inl ⟨rfl,rfl⟩
  silent := by rintro _ _ _ ⟨_⟩; rfl

theorem step_run (d : Fin 3) (l r : Outer m H) :
    ∃ w, w.length = 2 ∧ (read m H).Exec (l,cons (banner d) r) w d (l,cons .left r) :=
  ⟨_,rfl,.cons (Wire.Erased.mk (Edge.get d)) .right (.cons (Wire.Erased.mk (Edge.put d)) .left .nil)⟩

theorem step_forward (h : (read m H).Exec u w d v) :
    ∃ l r, u = (l,cons (banner d) r) ∧ v = (l,cons .left r) := by
  have h' : ∃ i l r, u = (l,cons (banner i) r) := by
    change Wire.Path (Wire.Erased Edge) .init _ _ (.done d) _ at h
    cases h with
    | cons e a _ =>
      cases e with
      | mk e => cases e; cases a; exact ⟨_,_,_,rfl⟩
  obtain ⟨i,l,r,rfl⟩ := h'
  obtain ⟨_,_,e⟩ := step_run i l r
  obtain ⟨rfl,_,he⟩ := h.unique e
  exact ⟨l,r,rfl,he⟩
end Mark


end Stability.WindowCode
