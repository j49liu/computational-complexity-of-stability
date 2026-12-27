import Stability.Section06.PeriodSegmentSignal

/-! A successful epoch has exactly one incoming edge for each display.
The idle readout edge preserves all the preceding unmatched pushes. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)


open Wire Panel

variable {m j b k : ℕ} {H : Type} {i : Bool} {a z w : Log m H}

def Skips (i : Bool) (w : Log m H) := ∀ c ∈ w, c.2 ≠ some i

theorem skip_app (h : Skips i a) (g : Skips i z) : Skips i (a ++ z) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (g c)

theorem skip_quiet (h : Quiet a) (i : Bool) : Skips i a :=
  fun c hc => by rw [h c hc]; simp

theorem skip_other {d : Bool} (h : Shown d j a) (hne : d ≠ i) : Skips i a := by
  obtain ⟨p,q,rfl,hp,hq,_⟩ := h
  apply skip_app (skip_quiet hp i)
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hm
  · exact fun he => hne (Option.some.inj he)
  exact skip_quiet hq i c hm

def Stamp (f : Symbol m H ≃ Stack.Letter b) (w : Log m H) (i : Bool) (j : ℕ) :=
  ∃ a z, w = a ++ pause (some i) :: z ∧ Skips i a ∧ Skips i z ∧
    Sentinels (moves f (a ++ [pause (some i)])) j

theorem stamp {f : Symbol m H ≃ Stack.Letter b} (hf : Numbered f)
    (h : Shown i j w) (ha : Skips i a) (hz : Skips i z) : Stamp f (a ++ w ++ z) i j := by
  obtain ⟨p,q,rfl,hp,hq,hs⟩ := h
  refine ⟨a ++ p,q ++ z,by simp,skip_app ha (skip_quiet hp i),skip_app (skip_quiet hq i) hz,?_⟩
  have he : Stack.written (moves f ((a ++ p) ++ [pause (some i)])) = Stack.written (moves f (a ++ p)) := by
    rw [moves_append,Stack.written,List.foldl_append]
    rfl
  rw [Sentinels,he]
  exact hs b f hf a

theorem both {f : Symbol m H ≃ Stack.Letter b} (hf : Numbered f)
    (ha : Shown false j a) (hz : Shown true k z) :
    Stamp f (a ++ z ++ [pause none]) false j ∧ Stamp f (a ++ z ++ [pause none]) true k := by
  have hp : Quiet ([pause none] : Log m H) := (quiet_cons ..).mpr ⟨rfl,by simp [Quiet]⟩
  have he : Skips false ([] : Log m H) := by simp [Skips]
  exact ⟨by simpa using stamp hf ha he (skip_app (skip_other hz (by decide)) (skip_quiet hp _)),
    stamp hf hz (skip_other ha (by decide)) (skip_quiet hp _)⟩


end Stability.Period.Routing.Chart.Segment
