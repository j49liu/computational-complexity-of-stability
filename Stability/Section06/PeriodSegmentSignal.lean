import Stability.Section06.PeriodSegmentInspection
import Stability.Section06.PeriodSegmentWirePorts
import Stability.AppendixA.WindowInspections

/-! A fresh display determines a pair of exact real coordinates on
both lifted runs and paths read from arbitrary real starting points. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)


variable {V J : Type} {b : ℕ} {R η : ℝ} {N : Set U}
  {g : Graph V J b} {i k : V} {u v : Bool → Word b} {l : List J} {j : ℕ}

def Signal (R η : ℝ) (x : Bool → ℝ) (j : ℕ) :=
  ∃ (w : List ℕ) (a c : ℝ), w.length = j ∧ |a| ≤ η ∧ |c| ≤ η ∧
    x true = Angle.encode R (w ++ [1]) a ∧ x false = Angle.encode R (w ++ [2]) c

theorem Width.digits (h : Width b R η) : ((b:ℝ)+1)/(R-1) ≤ η :=
  h.alphabet.trans (by linarith [h.positive])

theorem Run.fresh (hr : Run g i u l k v) (h : Width b R η)
    {m : Memory} (hm : ∀ a, Fresh R η (m a) (value R (u a))) :
    ∀ a, Fresh R η ((l.map g.action).foldl update m a) (value R (v a)) := by
  induction hr generalizing m with
  | nil => exact hm
  | cons he _ ih =>
    exact ih ((he.port h.large h.digits).fresh (by linarith [h.large]) h.thin hm)

theorem Run.signal (hr : Run g i u l k v) (h : Width b R η)
    (hs : Sentinels (l.map g.action) j) : Signal R η (value R ∘ v) j := by
  obtain ⟨w,m,n,hw,hl,hr'⟩ := hs
  have ha : ∀ a, Fresh R η (written (l.map g.action) a) (value R (v a)) :=
    hr.fresh h (m := fun _ => []) (fun _ => .nil _)
  have h₁ := ha true
  have h₂ := ha false
  rw [hl] at h₁
  rw [hr'] at h₂
  obtain ⟨x,hx,he⟩ := h₁.prefix ((value_bound h.large _).trans h.digits)
  obtain ⟨y,hy,hf⟩ := h₂.prefix ((value_bound h.large _).trans h.digits)
  exact ⟨w,x,y,hw,hx,hy,he,hf⟩

theorem Site.real_point (s : Site N R η) (h : Width b R η) (u : Bool → Word b) :
    s.real (s.point h u) = value R ∘ u := by
  funext a
  simp only [Site.real,Function.comp_apply,Site.point]
  rw [(s.recover u h).choose_spec.2.1,encode,pair_index]
  rfl


end Stability.Period.Routing.Chart.Segment
