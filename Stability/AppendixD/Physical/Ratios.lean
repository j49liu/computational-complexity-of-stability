import Stability.AppendixD.Physical.RatiosBase

/-! Exact physical ratios. No estimates have yet been applied to the
inward correction or to the optional perturbation in even degree. -/
noncomputable section
namespace Stability.Isolation.Physical.Track
open Plane LocalFlow Real ClockTime Stability.Isolation.Geometry
open Offsets (Plan Test M)

variable {f g : Test} {p : Plan f g} {z : p.Choice}
    {x : State} {σ t : ℝ} {e ℓ : ℕ} {even : Bool}

theorem hom_ratios (d : Compiler.Rows z)
    (r : Track z e σ (d.table.homogeneous ℓ e) x)
    (ht : 0 ≤ t) (hl : Live (d.table.homogeneous ℓ e).field x t) :
    let m := d.table.homogeneous ℓ e
    let y := run m.field x t
    2*m.C y/(2*m.B y) - r.pulse t = r.wave.phase.value (r.l.θ t) (r.phase t) ∧
    r.wave.radial.value (r.l.θ t) (r.phase t) - 2*m.A y/(2*m.B y) = σ^m.q/m.D y ∧
    0 < m.D y := by
  let m := d.table.homogeneous ℓ e
  let y := run m.field x t
  obtain ⟨hd,hv,hu,_⟩ := divided d r ht hl
  have hD : 0 < m.D y := hd
  obtain ⟨_,ha,hc⟩ := m.divide_clock (r.data.ne_zero r.inside ht hl) hD
  have hs : s m.c y = σ := r.parameter_at ht hl
  have hP : m.P y/m.D y = r.pulse t + r.wave.phase.value (r.l.θ t) (r.phase t) := hv
  have hU : m.U y/m.D y = r.wave.radial.value (r.l.θ t) (r.phase t) := hu
  have hzero : m.correction y = 0 := rfl
  refine ⟨?_,?_,hD⟩
  · rw [hc,hP,hzero,zero_div,add_zero,add_sub_cancel_left]
  · rw [ha,hU,hs,sub_sub_cancel]

theorem general_ratios (d : Compiler.Rows z)
    (r : Track z e σ (d.table.general even ℓ e) x)
    (ht : 0 ≤ t) (hl : Live (d.table.general even ℓ e).field x t) :
    let m := d.table.general even ℓ e
    let y := run m.field x t
    |2*m.C y/(2*m.B y) - r.pulse t - r.wave.phase.value (r.l.θ t) (r.phase t)| =
      |m.correction y/m.D y| ∧
    2*m.A y/(2*m.B y) =
      σ^(p.L+2) * (radius m x t * r.wave.radial.value (r.l.θ t) (r.phase t) -
        GeneralScale.damping (M p.L) σ * ((radius m x t)^2+σ)) - σ^m.q/m.D y ∧
    0 < m.D y := by
  let m := d.table.general even ℓ e
  let y := run m.field x t
  obtain ⟨hd,hv,_,hu⟩ := divided d r ht hl
  have hD : 0 < m.D y := hd
  obtain ⟨_,ha,hc⟩ := m.divide_clock (r.data.ne_zero r.inside ht hl) hD
  have hs : s m.c y = σ := r.parameter_at ht hl
  have hP : m.P y/m.D y = r.pulse t + r.wave.phase.value (r.l.θ t) (r.phase t) := hv
  have hU : m.U y/m.D y =
      σ^(p.L+2) * (radius m x t * r.wave.radial.value (r.l.θ t) (r.phase t) -
        GeneralScale.damping (M p.L) σ * ((radius m x t)^2+σ)) := hu
  refine ⟨?_,?_,hD⟩
  · rw [hc,hP]
    congr 1
    ring
  · rw [ha,hU,hs]

end Stability.Isolation.Physical.Track
