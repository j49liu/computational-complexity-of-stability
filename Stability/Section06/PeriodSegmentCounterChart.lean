import Stability.Section06.PeriodSegmentCuts
import Stability.Section06.PeriodSegmentTimes
import Stability.Section06.PeriodSegmentChains
import Stability.Section04.AngleInspection

/-! A smaller disk may miss some returns of a trajectory. Only
the true midpoint placements have to meet it on every return. -/
noncomputable section
namespace Stability.Period.Routing.Chart.Segment
open Set Stack Routing.Cross
open Stability.Period.Section (E)
open Countdown (Devices Header)
open Countdown.Midpoint Panel


open Angle
variable {d : Devices} {b : ℕ} {f : Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U}

structure CounterChart (d : Devices) (f : Symbol d.m d.H ≃ Stack.Letter b)
    (N : Set U) (G : U → U) (R η : ℝ) where
  net : Network N G R η (wireGraph (graph d) f)
  width : Width b R η
  numbered : Numbered f
  smooth : LocallyLipschitz G
  distinct : net.Distinct
  separated : ∀ j, (net.tube j).Separated
  clear : ∀ q, net.Clear q
  inspect : (graph d).Q
  site : Station (graph d) false inspect
  hit : U → Prop
  true_hit : ∀ u, hit ((net.site (graph d).start).place width u)
  entry : ∀ u ∈ N, hit u → ∃ x ∈ square η, u = (net.site (graph d).start).embed x
  ports : ∀ γ A D, A ≤ D → hit (γ A) → hit (γ D) →
    (∀ t ∈ Icc A D, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N) → net.Ports γ A D
  δ : ℝ
  large : 1000 < R
  small : δ < 1/100
  a : ℕ → ℝ
  low : ∀ e, scale 1 R e ≤ 1.01 * a e
  high : ∀ e, a e ≤ 1.01 * scale 1 R e
  readout : U → ℝ
  display : ∀ x ∈ square η, ∀ j, Signal R η ((net.site inspect).real x) j →
    |readout ((net.site inspect).embed x) / scale 1 R j - 1| < δ/40

namespace CounterChart
variable (o : CounterChart d f N G R η)

def Accepted (e : ℕ) (γ : ℝ → U) (A D : ℝ) :=
  ∀ t ∈ Icc A D, ∀ x ∈ square η, γ t = (o.net.site o.inspect).embed x →
    1/2 < o.readout (γ t)/o.a e ∧ o.readout (γ t)/o.a e < 2

def Count (e r : ℕ) :=
  ∃ (γ : ℝ → U) (A D : ℝ) (time : Fin (r+1) → ℝ), StrictMono time ∧
    time 0 = A ∧ time (Fin.last r) = D ∧
    (∀ i, time i ∈ Icc A D ∧ o.hit (γ (time i))) ∧
    (∀ t ∈ Icc A D, HasDerivAt γ (G (γ t)) t ∧ γ t ∈ N) ∧ o.Accepted e γ A D

theorem passes {e : ℕ} {x : ℝ} (h : |x / scale 1 R e - 1| < o.δ/40) :
    1/2 < x/o.a e ∧ x/o.a e < 2 := by
  have hp := scale_pos zero_lt_one (show 0 < R by linarith [o.large]) e
  have ha : 0 < o.a e := by linarith [o.low e]
  have hl := (lt_div_iff₀ hp).mp (show 0.9 < x / scale 1 R e by linarith [(abs_lt.mp h).1,o.small])
  have hu := (div_lt_iff₀ hp).mp (show x / scale 1 R e < 1.1 by linarith [(abs_lt.mp h).2,o.small])
  rw [lt_div_iff₀ ha,div_lt_iff₀ ha]
  constructor <;> linarith [o.low e,o.high e]

end CounterChart


end Stability.Period.Routing.Chart.Segment

