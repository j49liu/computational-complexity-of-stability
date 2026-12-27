import Stability.Section07.HomSection

/-! Compactify all selected finite runs at once. Values on the
endpoint disk are protected for every feature in the closed cube. -/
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


def reading (s : Section m q) (e : ℕ) (z : U) := pair z (Z (o.a e) (o.readout z) (s.Y z))

def actual (s : Section m q) : Set Joint :=
  {x | ∃ e γ c t, Selected o e γ c ∧ t ∈ Icc 0 c ∧ x = s.reading e (γ t)}

def region (B : Set U) :=
  (fun p : U × U => pair p.1 p.2) '' (B ×ˢ Regions.box)

def keep (s : Section m q) := closure s.actual ∪ region s.J

theorem region_compact {B : Set U} (h : IsCompact B) : IsCompact (region B) := by
  apply (h.prod (isCompact_Icc (a := fun _ : Fin 3 => (-1:ℝ)) (b := fun _ => 1))).image
  apply continuous_pi
  rintro (i|i) <;> simp only [Radial.Lift.Sensor.pair,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem enclosed : closure s.actual ⊆ region o.net.interior := by
  apply (region_compact (o.net.compact o.width).1).isClosed.closure_subset_iff.mpr
  rintro _ ⟨e,γ,c,t,h,ht,rfl⟩
  exact ⟨(γ t,Z (o.a e) (o.readout (γ t)) (s.Y (γ t))),
    ⟨((s.endpoints h).1 _ ht).2,cube (s.pos e) _ _⟩,rfl⟩

theorem live {x : Joint} (hx : x ∈ closure s.actual) : site x ∈ o.net.interior := by
  obtain ⟨⟨z,u⟩,hz,rfl⟩ := s.enclosed hx
  exact hz.1

theorem compact_keep : IsCompact s.keep :=
  ((region_compact (o.net.compact o.width).1).of_isClosed_subset
    isClosed_closure s.enclosed).union (region_compact s.compact)

end Section

end Stability.Homogeneous
