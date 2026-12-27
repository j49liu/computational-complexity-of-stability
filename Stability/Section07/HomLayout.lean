import Stability.Section07.HomResult
import Stability.Section07.ChartSectionsGauge

/-! Local constraints for the countdown layout. They use the old
disk only. No auxiliary disk, separator, lift or countdown inspection
is part of the input. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial Scalar Numeric Countdown.Midpoint
open Period.Routing (read read_smooth)
open Period.Routing.Chart (Success promote probe probe_q read_promote boost)
open Radial.Lift (Probe)
variable {K η : ℝ} {F : Constants K} {P : Lift.Chart} {d : Countdown.Devices}
  {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b} {seen : U → ℕ → Prop}

structure Layout (P : Lift.Chart) (F : Constants K) (seen : U → ℕ → Prop)
    (d : Countdown.Devices) (f : Panel.Symbol d.m d.H ≃ Stack.Letter b) (η : ℝ) where
  net : Network P.N P.G (Parameter.base ^ F.m) η (wireGraph (graph d) f)
  distinct : net.Distinct
  separated : ∀ j, (net.tube j).Separated
  clear : ∀ q, net.Clear q
  inside : net.interior ⊆ P.C
  ports : ∀ γ a c, a ≤ c → P.hit (γ a) → P.hit (γ c) → Arc P.G P.N γ a c → net.Ports γ a c
  visit : ∀ q, Station (graph d) false q → MapsTo (net.site q).embed (square η) P.A
  detect : ∀ q, Station (graph d) false q → ∀ u ∈ net.interior, u ∈ P.A →
    ∃ x ∈ square η, u = (net.site q).embed x
  measure : ∀ q, Station (graph d) false q → ∀ x ∈ square η, ∀ j,
    Signal (Parameter.base ^ F.m) η ((net.site q).real x) j → seen ((net.site q).embed x) j
  σ : ℝ
  positive : 0 < σ
  wide : σ*η/3 ≤ P.success.h
  away : Disjoint P.A P.success.disk
  straight : ∀ x ∈ square η, (net.site (graph d).start).embed x =
    ![P.success.center 0 + σ*x 0,P.success.center 1 + σ*x 1,P.success.center 2]

namespace Layout
variable (v : Layout P F seen d f η)
  {u : Success}

theorem contained (hz : u.z = P.success.z) (hs : (u.h:ℝ) < v.σ*η/3) {x : U}
    (hx : x ∈ u.disk) : P.hit x := by
  rw [Lift.Chart.hit,P.success.ray]
  have he : u.center = P.success.center := by funext i; change (u.z i:ℝ) = (P.success.z i:ℝ); rw [hz]
  obtain ⟨hr,hy⟩ := hx
  rw [Success.radiusSq,he] at hr
  rw [he] at hy
  have hp : 0 < (u.h:ℝ) := by exact_mod_cast u.positive
  exact ⟨hr.trans_lt (pow_lt_pow_left₀ (hs.trans_le v.wide) hp.le (by decide)),hy⟩

end Layout

end Stability.Homogeneous
