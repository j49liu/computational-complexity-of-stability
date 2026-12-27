import Stability.Section06.PeriodChartDisk
import Stability.Section07.SensorClosure
import Stability.Section07.UnsignedDecode

/-! # From the unweighted three-dimensional chart to the two test regions

All polynomial data in this file have just three variables. The scale
parameter enters only when evaluating the two inspection tests. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Set Filter Topology

open Stability.Period.Routing (read read_smooth)
open Stability.Period.Routing.Cross (Poly eval)
open Stability.Period.Routing.Chart (Success probe probe_q probe_field probe_vertical
  promote read_promote boost vertical)
open Sensor Transport

/-- Geometric data of the unweighted chart. C contains the true
executions. A and B are extended middle sections. -/
structure Chart where
  H : Fin 3 → Poly
  success : Success
  D : Poly
  Y : Poly
  N : Set U
  C : Set U
  A : Set U
  B : Set U
  active : IsOpen N
  bounded : Bornology.IsBounded N
  compact : IsCompact C
  contained : C ⊆ N
  avoids : ∀ x ∈ N, success.Q x ≠ 0
  closed : IsClosed A
  finiteB : IsCompact B
  privateB : Disjoint B success.disk
  oriented : ∀ x ∈ success.disk, 0 < Period.Routing.Chart.vertical (eval H x)
  atA : Middle (eval (boost success.R success.W H)) (read Y) C A
  atB : Middle (eval (boost success.R success.W H)) (read Y) C B

namespace Chart
variable (P : Chart) {K : ℝ}

def G := eval (boost P.success.R P.success.W P.H)
def L := probe P.H P.success.R P.success.W

theorem smooth (p : Poly) : ContDiff ℝ 1 (read p) :=
  contDiff_iff_contDiffAt.mpr (read_smooth _)

theorem continuous : Continuous P.G :=
  continuous_pi fun _ => (smooth _).continuous

theorem exterior : ∃ l : ℝ, ∀ u ∈ P.N ∪ P.B, u 0 < l := by
  obtain ⟨M,hM⟩ := (P.bounded.union P.finiteB.isBounded).isCompact_closure.exists_bound_of_continuousOn
    (continuous_apply (0 : Fin 3)).continuousOn
  refine ⟨M+1,fun u hu => ?_⟩
  have h := hM u (subset_closure hu)
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self (u 0)]

def bound := P.exterior.choose

theorem below : ∀ u ∈ P.N ∪ P.B, u 0 < P.bound := P.exterior.choose_spec

def slab := {u : U | u 0 < P.bound} ∩ P.success.diskᶜ

theorem clear {x : U} (hx : Ray (P.success.Q x)) : x ∉ P.slab :=
  fun h => h.2 (P.success.ray_mem hx)

def regions (F : Constants K) : Regions F.δ where
  N := P.N
  slab := P.slab
  A := P.A
  B := P.B
  first := protectedSet P.G (read P.D) (read P.Y) P.C P.A F.δ
  second := protectedSet P.G (read P.D) (read P.Y) P.C P.B F.δ
  active := P.active
  inner := (isOpen_lt (continuous_apply _) continuous_const).inter P.success.compact.isClosed.isOpen_compl
  sectionA := P.closed
  sectionB := P.finiteB
  subset _ hx := ⟨P.below _ (.inr hx),Set.disjoint_left.mp P.privateB hx⟩
  exterior := ⟨P.bound,fun u hu => ⟨fun h => (P.below u (.inl h)).not_ge hu.le,
    fun h => hu.not_ge h.1.le⟩⟩
  compact := protected_compact P.compact
  closed := isClosed_closure
  stay _ hx := P.contained (protected_live P.compact hx)
  index _ hx ha hj := (protected_core P.atA P.compact P.continuous (smooth _) (smooth _)
    F.positive F.small hx ha hj).windows F.positive F.small |>.1
  radius _ hx ha hj := (protected_core P.atB P.compact P.continuous (smooth _) (smooth _)
    F.positive F.small hx ha hj).windows F.positive F.small |>.2

def site (F : Constants K) (r : ℚ) (hr : 0 < (r:ℝ)) (hw : F.w = 2*Real.pi*(r:ℝ)) :
    Probe.Site K where
  B := F
  L := P.L
  D := promote P.D
  Y := promote P.Y
  r := r
  pos := hr
  width := hw
  R := P.regions F
  meets a _ := (P.success.probe_oriented P.oriented a).1
  upward a _ := (P.success.probe_oriented P.oriented a).2
  away a _ u hu := P.clear (by rwa [L,probe_q] at hu)
  planeA _ u hu := (read_promote _ _ _).trans (P.atA.plane u hu)
  planeB _ u hu := (read_promote _ _ _).trans (P.atB.plane u hu)

end Chart
end Stability.Radial.Lift
