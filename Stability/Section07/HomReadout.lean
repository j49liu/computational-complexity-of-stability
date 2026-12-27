import Stability.Section07.HomRim
import Stability.Section06.PeriodSegmentDisk

/-! The original straight section supplies the second marker and
the static inspection. The rational input scale is chosen uniformly. -/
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

namespace Layout
variable (v : Layout P F seen d f η)

theorem section_data (h : Width b (Parameter.base ^ F.m) η) (hf : Panel.Numbered f)
    (r : P.Reading F) (hr : r.seen = seen) (v : Layout P F seen d f η) :
    ∃ (o : CounterChart d f P.N P.G (Parameter.base ^ F.m) η) (m : Marker o),
      Nonempty (Section m (Parameter.code F.m)) := by
  obtain ⟨u,hz,_,hs,hd,hp,hu⟩ := (v.net.site (graph d).start).small_disk
    h F.large P.success.z v.positive v.straight
  obtain ⟨i,hi⟩ := station (inspection d)
  have hg : ContDiff ℝ 1 P.G := contDiff_pi.mpr fun j =>
    contDiff_iff_contDiffAt.mpr (read_smooth _)
  let o : CounterChart d f P.N P.G (Parameter.base ^ F.m) η :=
    { net := v.net
      width := h
      numbered := hf
      smooth := hg.locallyLipschitz
      distinct := v.distinct
      separated := v.separated
      clear := v.clear
      inspect := i
      site := hi
      hit := fun z => Ray (u.Q z)
      true_hit := hu
      entry := fun z _ hhit => by
        obtain ⟨x,hx,he⟩ := hp z (u.ray_mem hhit)
        exact ⟨x,hx,he.symm⟩
      ports := fun γ a c ha hb hc => v.ports _ _ _ ha
        (v.contained hz hs (u.ray_mem hb)) (v.contained hz hs (u.ray_mem hc))
      δ := F.δ
      large := F.large
      small := F.small
      a := fun e => val (Parameter.code F.m e)
      low := fun e => (Parameter.admissible F.large e).1
      high := fun e => (Parameter.admissible F.large e).2
      readout := read P.D
      display := fun x hx j hj => r.measure _ _ (by rw [hr]; exact v.measure i hi x hx j hj) }
  let H := boost P.success.R P.success.W P.H
  let m : Marker o :=
    { Q := u.Q
      smooth := by
        rw [Success.Q,← probe_q H _ _ 0]
        exact Probe.smooth _ _ _
      avoids := fun _ _ _ hsel _ ht => avoids (o := o) (u := u) (fun _ => Iff.rfl) hp hsel ht
      ray := fun _ _ => Iff.rfl
      positive := fun z _ he => v.oriented hz hs z he }
  refine ⟨o,m,⟨{
    code := (Parameter.code_pr F.m).to_comp
    parameter := fun _ => rfl
    small := F.positive
    close := fun e => (Parameter.relative F.large e).trans
      (F.accurate.le.trans (by change F.δ/500 ≤ F.δ/2; linarith [F.positive]))
    active := P.active
    J := u.disk
    compact := u.compact
    inside := hd
    ray := fun _ => u.ray_mem
    A := P.A
    closed := P.closed
    away := v.away.mono_right (fun _ hmem => P.success.ray_mem (v.contained hz hs hmem))
    includes := v.visit i hi
    restrict := v.detect i hi
    Y := read P.Y
    smooth := Lift.Chart.smooth _
    regular := Lift.Chart.smooth P.D
    middle := ⟨P.atA.plane,fun x hx => P.atA.up _ (v.inside hx),?_⟩
    probe := probe H u.R u.W
    base := ?_
    mark := fun e => probe_q H u.R u.W _
    Dp := promote P.D
    Yp := promote P.Y
    read := fun _ z => read_promote _ z _
    height := fun _ z => read_promote _ z _ }⟩⟩
  · intro x hx hxa
    filter_upwards [P.atA.extend x (v.inside hx) hxa] with z hz
    exact fun h => hz (v.inside h)
  intro e
  funext x j
  exact read_promote _ x (H j)

end Layout

end Stability.Homogeneous

