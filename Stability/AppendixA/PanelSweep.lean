import Stability.AppendixA.PanelValidate

/-! The return scan reads the last copy of the word and the middle
marker. A nonempty copy starts by writing the second sentinel. For
an empty copy that sentinel is written by crossing the marker. -/
namespace Stability.Panel
open Transfer Wire
open Stream' (cons)


namespace Sweep
inductive Phase
  | start | out | bounce | spare | copy | done
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.start,.out,.bounce,.spare,.copy,.done},by intro s; cases s <;> simp⟩

variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

inductive Edge : Bare Phase (Track m) (Ink H)
  | open : Edge .start (.cross true .left .left) .out
  | pass (c) : Edge .out (.cross true (.col c) (.col c)) .out
  | endmark : Edge .out (.cross true .right .right) .bounce
  | turn : Edge .bounce (.cross false .right .right) .spare
  | gap : Edge .spare (.cross false (.col Panel.gap) (.col Panel.gap)) .spare
  | first : Edge .spare (.cross false (.col unitCol) (.col Panel.gap)) .copy
  | empty : Edge .spare (.cross false (.col mark) (.col Panel.gap)) .done
  | unit : Edge .copy (.cross false (.col unitCol) (.col unitCol)) .copy
  | tag : Edge .copy (.cross false (.col mark) (.col unitCol)) .done

def plain (m : ℕ) (H : Type) : Plain Phase (Track m) (Ink H) where
  edge := Edge
  start := .start
  stop := .done
  first := by intro _ _ h; cases h
  last := by intro _ _ h; cases h
  split := by
    intro p c q d r h k
    obtain ⟨_,_,h₁,h₂,h₃,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp [h₁,h₂,h₃,h₁.symm,h₂.symm,h₃.symm]; done)
    rename_i a b
    by_cases e : a = b
    · subst b; exact .inl ⟨rfl,rfl⟩
    exact .inr (.read (fun h => e (Letter.col.inj h)))
  join := by
    intro p c q d r h k
    obtain ⟨_,_,_,_,h₃,_⟩ := distinct (m := m) (H := H)
    cases h <;> cases k <;> try exact .inl ⟨rfl,rfl⟩
    all_goals try (right; apply Separate.read; simp [h₃,h₃.symm]; done)
    rename_i a b
    by_cases e : a = b
    · subst b; exact .inl ⟨rfl,rfl⟩
    exact .inr (.read (fun h => e (Letter.col.inj h)))

abbrev Route (m : ℕ) (H : Type) := Wire.Path (Wire.Erased (Edge (m := m) (H := H)))

def write (m : ℕ) (H : Type) := (plain m H).graph

def pass (xs : List (Column m H)) : Log m H := xs.map fun c => right (.col c)
def back (xs : List (Column m H)) : Log m H := xs.map fun c => left (.col c)

def send (a b : Column m H) : Signal m H := Wire.step (.cross false (.col a) (.col b))

def code (j : ℕ) : Log m H := match j with
  | 0 => [send mark gap]
  | i+1 => send unitCol gap :: (back (List.replicate i unitCol) ++ [send mark unitCol])

def tail (j k : ℕ) : List (Column m H) :=
  mark :: (List.replicate j unitCol ++ List.replicate k gap)

def body (x j k : ℕ) : List (Column m H) :=
  floor :: (List.replicate x unitCol ++ mark :: (List.replicate j unitCol ++ tail j k))

def log (x j k : ℕ) : Log m H :=
  right .left :: (pass (body x j k) ++ right .right :: left .right ::
    (back (List.replicate k gap) ++ code j))

end Sweep


end Stability.Panel
