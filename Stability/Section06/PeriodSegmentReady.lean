import Stability.Section06.PeriodSegmentPaths

/-! # Existence of the smooth data for any finite wire circuit -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Metric Stack Angle Routing.Cross
open Stability.Period.Section (E)
open Stability.Period.Routing.Chart.Tube (Box)
variable {b : ℕ} {R η : ℝ} {e : Move b}

open Tube.Motion Filter Topology
namespace WireEmbedding
variable {I A : Type} {p : Wire.Block I A} {f : Transfer.Letter I A ≃ Letter b}
  {m : ℕ} {x y : ℝ} {s : Pull.System x y} {K N : Set U}
  {T : Set (U × Form)} {d : Success} {r : U → Z}
  {X Y : U → ℝ} {v : WireEmbedding p f (rho^m) η}

theorem ready_at (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b) {δ : ℚ}
    (hw : Width b (rho^m) δ) (ht : (δ:ℝ) < 1/4)
    (hx : Branch.Small 1 x) (hy : Branch.Small 4 y) (hp : 0 < x) (hq : 0 < y) :
    ∃ o : Setup p f m δ, o.x = x ∧ o.y = y ∧ o.Ready := by
  obtain ⟨s,h₀,hs⟩ := safe_generators hx hy hp hq
  obtain ⟨v,hi,r,X,Y,h⟩ := install p f hw ht s
  exact ⟨⟨hw,ht,v,hi,x,y,hx,hy,s,r,X,Y,h⟩,rfl,rfl,h.paths hi hw h₀ hs,
    h.reference.smooth₂ (fun i t _ => (hs i).smooth t)⟩

theorem ready (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b) {δ : ℚ}
    (hw : Width b (rho^m) δ) (ht : (δ:ℝ) < 1/4) :
    ∃ o : Setup p f m δ, o.Ready := by
  obtain ⟨o,_,_,h⟩ := ready_at p f hw ht (x := 1/4) (y := 1/8)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num) (by norm_num)
  exact ⟨o,h⟩

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
