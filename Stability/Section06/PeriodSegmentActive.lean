import Stability.Section06.PeriodSegmentSetup
import Stability.Section06.PeriodSegmentAperture
import Stability.Section06.PeriodSegmentCarrier

/-! # The active set contains the compact network -/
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

namespace Setup
variable {δ : ℚ} (o : Setup p f m δ)

theorem nonempty (p : Wire.Block I A) (f : Transfer.Letter I A ≃ Letter b)
    (hw : Width b (rho^m) δ) (ht : (δ:ℝ) < 1/4) :
    Nonempty (Setup p f m δ) := by
  have hx : Branch.Small 1 (1/4) := by constructor <;> norm_num
  have hy : Branch.Small 4 (1/8) := by constructor <;> norm_num
  obtain ⟨s⟩ := Pull.System.exists_system hx hy
  exact exists_setup p f hw ht hx hy s

theorem active_site (i : p.Q) (u : E) (hu : u ∈ square δ) :
    o.v.atSite i (0,u) ∈ o.v.active :=
  Or.inl (mem_iUnion.mpr ⟨i,(0,u),⟨by norm_num,hu⟩,rfl⟩)

theorem access : o.v.Access o.success o.v.active where
  site := o.active_site
  avoids := o.v.marker_passage o.isolated o.width o.thin p.start o.positive rfl
  core j := by
    rintro ⟨t,u⟩ ⟨⟨hl,hr⟩,hu⟩
    have hp := o.width.inside _ hu
    rcases hl.eq_or_lt with ht|ht
    · change 0 = t at ht
      subst t
      rw [o.v.start j _ (by norm_num),mul_zero]
      exact o.active_site j.src u (section_mem o.width.positive hp.1)
    rcases hr.eq_or_lt with ht'|ht'
    · change t = 1 at ht'
      subst t
      rw [o.v.finish j _ (by norm_num),sub_self,mul_zero]
      exact o.active_site j.dst _ (section_mem o.width.positive hp.2)
    exact Or.inr (mem_iUnion.mpr ⟨j,(t,u),⟨⟨ht,ht'⟩,o.width.core_exit _ hu⟩,rfl⟩)

theorem inside : o.v.skeleton ⊆ o.v.active := by
  rintro _ (hu|hu)
  · obtain ⟨i,u,hx,rfl⟩ := mem_iUnion.mp hu
    exact o.active_site i u (mem_ball_zero_iff.mpr
      (by linarith [mem_closedBall_zero_iff.mp hx,o.width.positive]))
  obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hu
  exact o.access.core j hz

def data := o.access.data o.width o.installed

theorem prescribed : o.data.drawing.Prescribed o.X o.Y :=
  o.access.prescribed o.width o.installed

end Setup

end WireEmbedding
end Stability.Period.Routing.Chart.Segment
