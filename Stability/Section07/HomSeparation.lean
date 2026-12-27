import Stability.Section07.HomSamples

/-! The closed positive data miss the forbidden data, including
limits along runs whose input scale tends to zero. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment Period.Routing.Cross

open Radial.Lift.Sensor Scalar Numeric Filter Topology
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {q : ℕ → QCode}

namespace Section
variable (s : Section m q)

theorem window {x : Joint} (hx : x ∈ closure s.actual)
    (ha : site x ∈ s.A) (hj : Z₃ x = 0) : indexWindow x := by
  obtain ⟨M,hM⟩ := near_crossing s.middle (o.net.compact o.width).1
    o.smooth.continuous s.regular s.smooth (s.live hx) ha s.compact.isClosed
    (Set.disjoint_left.mp s.away ha) o.δ
  have hz : Continuous Z₃ := continuous_apply _
  have hj' : Z₃ x < threshold o.δ M := hj.trans_lt (threshold_pos s.small _)
  have hf := (mem_closure_iff_frequently.mp hx).and_eventually
    ((site_cont.continuousAt.eventually hM).and (hz.continuousAt.eventually (gt_mem_nhds hj')))
  suffices hh : Core o.δ x from (hh.windows s.small o.small).1
  apply (core_closed o.δ).mem_of_frequently_of_tendsto _ tendsto_id
  apply hf.mono
  rintro _ ⟨⟨e,γ,c,t,h,ht,rfl⟩,hD,hj'⟩
  obtain ⟨hv,ha,hb,hd⟩ := s.endpoints h
  have hp := Angle.scale_pos zero_lt_one (show 0 < R by linarith [o.large]) e
  exact core (s.pos e) hp s.small o.small (s.close e)
    (hD γ t _ c rfl hv ht ha hb hp hd) hj'

def reject (s : Section m q) := (site ⁻¹' Nᶜ) ∪
  ((site ⁻¹' s.A) ∩ {x | Z₃ x = 0} ∩ {x | indexWindow x}ᶜ)

theorem closed_reject : IsClosed s.reject :=
  (s.active.isClosed_compl.preimage site_cont).union
    (((s.closed.preimage site_cont).inter
      (isClosed_eq (continuous_apply _) continuous_const)).inter index_open.isClosed_compl)

theorem disjoint : Disjoint s.keep s.reject := by
  apply Set.disjoint_left.mpr
  rintro x (hx|⟨⟨z,u⟩,h,rfl⟩) (hn|⟨⟨ha,hj⟩,hn⟩)
  · exact hn ((o.net.compact o.width).2 (s.live hx))
  · exact hn (s.window hx ha hj)
  · exact hn (s.inside h.1)
  exact Set.disjoint_left.mp s.away (show z ∈ s.A from ha) h.1
end Section

end Stability.Homogeneous

