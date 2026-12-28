import Stability.AppendixD.Track
import Stability.AppendixD.Compiler.Loss

/-! On any lifted interior orbit the rows for the two oscillations
share the clock denominator. The clock primitive cancels the fast
phase, leaving only the prescribed physical sine and cosine. -/
noncomputable section
namespace Stability.Isolation.Physical.Track
open Plane LocalFlow Real ClockTime Stability.Isolation.Geometry
open Offsets (Plan Test M)
open Compiler (doubledPoint)
open Clock.Grid (weight)

variable {f g : Test} {p : Plan f g} {z : p.Choice}
    {m : Model} {x : State} {σ t : ℝ} {e : ℕ}

theorem parameter_at (r : Track z e σ m x) (ht : 0 ≤ t) (hl : Live m.field x t) :
    s (z.limit e) (run m.field x t) = σ := by
  rw [← r.c,r.data.parameter ht hl,r.parameter]

theorem phase_value (r : Track z e σ m x) (t : ℝ) :
    r.wave.phase.value (r.l.θ t) (r.phase t) =
      σ^(M p.L+8)*weight p.m (10^6) (r.l.θ t)*sin (r.l.p t) := by
  rw [Signal.phase_value,phase,add_sub_cancel_right,sub_add_cancel]
  rfl

theorem radial_value (r : Track z e σ m x) (t : ℝ) :
    r.wave.radial.value (r.l.θ t) (r.phase t) =
      σ^(M p.L+8)*weight p.m (10^6) (r.l.θ t)*cos (2*r.l.p t) := by
  rw [Signal.radial_value,phase,add_sub_cancel_right,sub_add_cancel]
  rfl

private theorem velocity_at (d : Compiler.Rows z) {a b θ u : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < σ) (hu : σ ≤ z.limit e)
    (he : s (z.limit e) (doubledPoint a b θ u) = σ) :
    d.E e (doubledPoint a b θ u) =
      d.D e (doubledPoint a b θ u) * (z.device hs hu).velocity θ := by
  subst σ
  exact d.phase_eq ha hb hs hu

theorem rows_at (d : Compiler.Rows z) (r : Track z e σ m x)
    (ht : 0 ≤ t) (hl : Live m.field x t) :
    let y := run m.field x t
    0 < d.D e y ∧ d.E e y = d.D e y * r.pulse t ∧
      d.F e y = d.D e y * (weight p.m (10^6) (r.l.θ t) * sin (r.l.p t)) ∧
      d.L e y = d.D e y * (weight p.m (10^6) (r.l.θ t) * cos (2*r.l.p t)) := by
  let y := run m.field x t
  have h : doubledPoint (√(Z y)) (√(W y)) (r.l.θ t) (r.l.p t) = y :=
    r.l.point_eq t ht hl
  have hs := r.parameter_at ht hl
  obtain ⟨hz,hw⟩ := r.data.off_axes r.inside ht hl
  have ha := sqrt_pos.mpr hz
  have hb := sqrt_pos.mpr hw
  refine ⟨d.interior e y hz hw (r.pos.trans_eq hs.symm),?_,?_,?_⟩
  · have hv := velocity_at d (θ := r.l.θ t) (u := r.l.p t) ha hb r.pos r.small.le
      (by rw [h]; exact hs)
    rw [h] at hv
    exact hv
  · have hv := d.sin_eq e ha hb (r.l.θ t) (r.l.p t)
    rw [h] at hv
    exact hv
  · have hv := d.cos_eq e ha hb (r.l.θ t) (r.l.p t)
    rw [h] at hv
    exact hv

theorem divided (d : Compiler.Rows z) (r : Track z e σ m x)
    (ht : 0 ≤ t) (hl : Live m.field x t) :
    let y := run m.field x t
    0 < d.D e y ∧
    d.table.V e y / d.D e y = r.pulse t + r.wave.phase.value (r.l.θ t) (r.phase t) ∧
    d.table.homU e y / d.D e y = r.wave.radial.value (r.l.θ t) (r.phase t) ∧
    d.table.genU e y / d.D e y =
      σ^(p.L+2) * (radius m x t * r.wave.radial.value (r.l.θ t) (r.phase t) -
        GeneralScale.damping (M p.L) σ * ((radius m x t)^2+σ)) := by
  obtain ⟨hd,he,hf,hl'⟩ := rows_at d r ht hl
  let y := run m.field x t
  have hs : d.table.S e y = σ := r.parameter_at ht hl
  have hh : d.table.H e y = GeneralScale.damping (M p.L) σ := by
    rw [Compiler.Cleared.H,hs,GeneralScale.damping]
    change σ^(M p.L+8+M p.L) = _
    congr 1
    omega
  have hD : d.table.D e y = d.D e y := rfl
  have hE : d.table.E e y = d.E e y := rfl
  have hF : d.table.F e y = d.F e y := rfl
  have hL : d.table.L e y = d.L e y := rfl
  have hB : d.table.b = M p.L+8 := rfl
  have hR : d.table.r = p.L+2 := rfl
  refine ⟨hd,?_,?_,?_⟩
  · rw [Compiler.Cleared.V,hE,hF,hs,hB,he,hf,phase_value,div_eq_iff hd.ne']
    ring
  · rw [Compiler.Cleared.homU,hs,hB,hL,hl',radial_value,div_eq_iff hd.ne']
    ring
  · rw [Compiler.Cleared.genU,hs,hB,hL,hD,hR,hh,hl',radial_value,div_eq_iff hd.ne']
    change _ = σ^(p.L+2) * (X y * _ - _ * ((X y)^2+σ)) * d.D e y
    ring

end Stability.Isolation.Physical.Track
