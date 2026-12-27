import Stability.Section06.PeriodSegmentCountdown

/-! Inspection guarantees survive concatenation of any number of
epochs. The fresh prefix may start after an arbitrary earlier trace. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


open Wire

variable {b m j : ℕ} {H : Type} {f : Symbol m H ≃ Stack.Letter b} {a z : Log m H}

def Certified (f : Symbol m H ≃ Stack.Letter b) (j : ℕ) (w : Log m H) :=
  ∀ a d z, w = a ++ d :: z → d.2 = some false →
    ∀ u : Log m H, Sentinels (moves f (u ++ a ++ [d])) j

theorem certified_quiet (h : Quiet a) : Certified f j a := by
  rintro p d z rfl hd
  exact (skip_quiet h false d (by simp) hd).elim

theorem Certified.append (ha : Certified f j a) (hz : Certified f j z) :
    Certified f j (a ++ z) := by
  intro p d c h hd u
  rcases List.append_eq_append_iff.mp h with ⟨l,rfl,he⟩ | ⟨l,rfl,he⟩
  · simpa only [List.append_assoc] using hz l d c he hd (u ++ a)
  · cases l with
    | nil =>
      simpa only [List.append_nil] using hz [] d c he.symm hd (u ++ p)
    | cons e l =>
      rw [List.cons_append] at he
      obtain rfl := (List.cons.inj he).1
      exact ha p _ l rfl hd u

theorem certified (hf : Numbered f) (ha : Shown false j a) : Certified f j a := by
  obtain ⟨p,r,rfl,hp,hr,hs⟩ := ha
  intro a d z e hd u
  rcases List.append_eq_append_iff.mp e with ⟨l,rfl,he⟩|⟨l,rfl,he⟩
  · cases l with
    | nil =>
      obtain rfl := (List.cons.inj he).1
      rw [List.append_nil]
      have hm : Stack.written (moves f ((u ++ p) ++ [pause (some false)])) =
          Stack.written (moves f (u ++ p)) := by
        rw [moves_append,Stack.written,List.foldl_append]; rfl
      rw [Sentinels,hm]
      exact hs b f hf u
    | cons e l =>
      rw [List.cons_append] at he
      rw [(List.cons.inj he).2] at hr
      exact (skip_quiet hr false _ (by simp) hd).elim
  · cases l with
    | nil =>
      rw [List.append_nil] at hs
      obtain rfl := (List.cons.inj he).1
      have hm : Stack.written (moves f ((u ++ a) ++ [pause (some false)])) =
          Stack.written (moves f (u ++ a)) := by
        rw [moves_append,Stack.written,List.foldl_append]; rfl
      rw [Sentinels,hm]
      exact hs b f hf u
    | cons e l =>
      rw [List.cons_append] at he
      obtain rfl := (List.cons.inj he).1
      exact (skip_quiet hp false _ (by simp) hd).elim


end Stability.Period.Routing.Chart.Segment
