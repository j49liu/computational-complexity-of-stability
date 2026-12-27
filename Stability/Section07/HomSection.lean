import Stability.Section07.HomCrossing
import Stability.Section07.HomStatic

/-! Local geometry for the static sensor. The extended section
agrees with the working section on the compact set of true lifts. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial.Lift.Sensor Scalar Numeric Filter Topology
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {q : ℕ → QCode}


structure Section (m : Marker o) (q : ℕ → QCode) where
  code : Computable q
  parameter : ∀ e, val (q e) = o.a e
  small : 0 < o.δ
  close : ∀ e, |o.a e / Angle.scale 1 R e - 1| ≤ o.δ/2
  active : IsOpen N
  J : Set U
  compact : IsCompact J
  inside : J ⊆ N
  ray : ∀ z, Ray (m.Q z) → z ∈ J
  A : Set U
  closed : IsClosed A
  away : Disjoint A J
  includes : MapsTo (o.net.site o.inspect).embed (square η) A
  restrict : ∀ z ∈ o.net.interior, z ∈ A →
    ∃ x ∈ square η, z = (o.net.site o.inspect).embed x
  Y : U → ℝ
  smooth : ContDiff ℝ 1 Y
  regular : ContDiff ℝ 1 o.readout
  middle : Middle G Y o.net.interior A
  probe : Radial.Lift.Probe
  base : ∀ e, Radial.Lift.Probe.field probe.F (val (q e)) = G
  mark : ∀ e, probe.Q (val (q e)) = m.Q
  Dp : Radial.Lift.Polynomial
  Yp : Radial.Lift.Polynomial
  read : ∀ e z, Radial.Lift.readAt (val (q e)) z Dp = o.readout z
  height : ∀ e z, Radial.Lift.readAt (val (q e)) z Yp = Y z

namespace Section
variable (s : Section m q)
include s

theorem pos (e : ℕ) : 0 < o.a e := by
  have hp := Angle.scale_pos zero_lt_one (show 0 < R by linarith [o.large]) e
  have h : 0 < o.a e / Angle.scale 1 R e := by linarith [(abs_le.mp (s.close e)).1,o.small]
  exact (div_pos_iff_of_pos_right hp).mp h

theorem endpoints (hs : Selected o e γ c) :
    Arc G o.net.interior γ 0 c ∧ γ 0 ∈ s.J ∧ γ c ∈ s.J ∧
    ∀ t ∈ Icc 0 c, γ t ∈ s.A →
      |o.readout (γ t)/Angle.scale 1 R e - 1| < o.δ/40 := by
  obtain ⟨hg,_,_,_,_,tr,hc⟩ := hs
  obtain ⟨times,_,hm,ha,hd⟩ := tr.returns o.true_hit
  have he (i) := s.ray _ ((m.ray _ (hg _ (hm i).1).2).mp (hm i).2)
  refine ⟨fun t h => ⟨(hg _ h).1,tr.inside _ h⟩,ha ▸ he 0,hd ▸ he _,fun t h ht => ?_⟩
  obtain ⟨x,hx,eq⟩ := s.restrict _ (tr.inside _ h) ht
  rw [eq]
  exact o.display x hx _ (tr.chain o.site hc o.distinct (o.clear _) h hx eq)
end Section

end Stability.Homogeneous
