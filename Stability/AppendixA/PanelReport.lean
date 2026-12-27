import Stability.AppendixA.PanelNumber
import Stability.AppendixA.WireLocation

/-! A single physical display, with one marked idle entrance and
one unmarked idle exit. The inverse restores the original tape. -/
namespace Stability.Panel
open Transfer Wire Unary


variable {m k n x y j : ℕ} {H : Type} {l r : Outer m H} {u v : Sheet m H}
  {w a : Log m H}

variable {Q : Type} [Fintype Q] (d : Device m Q H)

def work := ((machine d).seq (machine (prepare m H)) none).seq (Sweep.write m H) none
def display (b : Bool) := visit (work d) b

theorem silent_work : Silent (work d) :=
  ((silent_machine d).seq (silent_machine _)).seq (Sweep.plain m H).silent

theorem located (b : Bool) : Located (display d b) b := (silent_work d).located b

variable {i b : Bool}

theorem avoids (h : i ≠ b) : Avoids (display d i) b := (silent_work d).other h

/-- The trace has just one inspection. The prefix supplies the
required digits even after any earlier trace. -/
def Shown (i : Bool) (j : ℕ) (a : Log m H) :=
  ∃ p q, a = p ++ pause (some i) :: q ∧ Quiet p ∧ Quiet q ∧
    ∀ (b : ℕ) (f : Symbol m H → Stack.Letter b), Numbered f →
      ∀ z : Log m H, Stack.Sentinels (moves f (z ++ p)) j

theorem shown_report (p : Log m H) (x j k : ℕ) (i : Bool)
    (h : Quiet (p ++ Sweep.log x j k)) :
    Shown i j (report i (p ++ Sweep.log x j k)) := by
  refine ⟨_,_,rfl,h,(quiet_cons _ _).mpr ⟨rfl,h.undo⟩,?_⟩
  intro b f hf z
  rw [← List.append_assoc]
  exact Sweep.sentinels f hf x j k _

theorem Shown.before (h : Shown i j a) (hw : Quiet w) : Shown i j (w ++ a) := by
  obtain ⟨p,q,rfl,hp,hq,hs⟩ := h
  refine ⟨w ++ p,q,(List.append_assoc ..).symm,(quiet_append _ _).mpr ⟨hw,hp⟩,hq,?_⟩
  intro b f hf z
  rw [← List.append_assoc]
  exact hs b f hf _

theorem Shown.after (h : Shown i j a) (hw : Quiet w) : Shown i j (a ++ w) := by
  obtain ⟨p,q,rfl,hp,hq,hs⟩ := h
  exact ⟨p,q ++ w,List.append_assoc ..,hp,(quiet_append _ _).mpr ⟨hq,hw⟩,hs⟩


end Stability.Panel

