import Stability.Section06.PeriodChartWalk
import Stability.Section04.Fresh

/-! # A run of physical transfers certifies the real display

The run may start above two arbitrary real tails. Only writes made
during this run can be used in the final inspection. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Realized
open Routing.Cross Set Stability.Stack
open Pull (System)
variable {K : Set U} {T : Set (U × Form)} {d : Success} {L : Poly}
    {r q η : ℝ} {b m : ℕ} {x y : U} {w : List (Move b)}

inductive Trail (f : Realized d K T L) (p : U → Z) (s : System r q) (η : ℝ) (m : ℕ) :
    U → List (Move b) → U → Prop where
  | nil {x : U} : (∀ i, |f.codes p s.actions x i| ≤ η) → Trail f p s η m x [] x
  | cons {x y z : U} {v : Move b} {w : List (Move b)} :
    (∀ i, |f.codes p s.actions x i| ≤ η) → f.Walk p s x (loops m v) y →
      Trail f p s η m y w z → Trail f p s η m x (v::w) z

variable {f : Realized d K T L} {p : U → Z} {s : System r q}

theorem Trail.bound (h : f.Trail p s η m x w y) : ∀ i, |f.codes p s.actions x i| ≤ η := by
  cases h <;> assumption

theorem Trail.writes (h : f.Trail p s η m x w y) (ht : f.Tracks p)
    (hη : η < 1/2) {a : Memory}
    (h₀ : ∀ i, Fresh (rho^m) η (a i) (f.codes p s.actions x i)) :
    (∀ i, |f.codes p s.actions y i| ≤ η) ∧
    ∀ i, Fresh (rho^m) η (w.foldl update a i) (f.codes p s.actions y i) := by
  induction h generalizing a with
  | nil hx => exact ⟨hx,h₀⟩
  | cons hx he h ih =>
    have hp := run_port s.actions hx h.bound (he.exact ht)
    have hρ : 0 < rho := zero_lt_one.trans one_lt_rho
    exact ih (hp.fresh (by positivity) hη h₀)

theorem Trail.sentinels (h : f.Trail p s η m x w y) (ht : f.Tracks p) (hη : η < 1/2)
    {j : ℕ} (hs : Sentinels w j) :
    ∃ (l : List ℕ) (u v : ℝ), l.length = j ∧ |u| ≤ η ∧ |v| ≤ η ∧
      f.codes p s.actions y true = Angle.encode (rho^m) (l ++ [1]) u ∧
      f.codes p s.actions y false = Angle.encode (rho^m) (l ++ [2]) v := by
  obtain ⟨l,a,b,hl,ha,hb⟩ := hs
  obtain ⟨h₁,h₂⟩ := h.writes ht hη (a := fun _ => []) (fun _ => .nil _)
  change ∀ i, Fresh (rho^m) η (written w i) (f.codes p s.actions y i) at h₂
  have hu := h₂ true
  have hv := h₂ false
  rw [ha] at hu
  rw [hb] at hv
  obtain ⟨u,hu,eu⟩ := hu.prefix (h₁ _)
  obtain ⟨v,hv,ev⟩ := hv.prefix (h₁ _)
  exact ⟨l,u,v,hl,hu,hv,eu,ev⟩

end Stability.Period.Routing.Chart.Realized
