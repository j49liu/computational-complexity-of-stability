import Stability.AppendixD.GeneralPhysicalSections
import Stability.AppendixD.TrackLaunch

/-! # Launches and radial bounds for the general field

Choose corrected phase π at time zero. If the orbit remains below
its target, every partial turn has bounded logarithmic variation.
Consequently the orbit cannot stall before the next section. -/

noncomputable section
namespace Stability.Isolation.Physical
open Plane LocalFlow Real Set Filter Topology Passage ClockTime ClockTime.GeneralScale
open Stability.Isolation.Geometry
open Offsets (Plan Test M)

variable {G : Test} {p : Plan (fun _ _ => 1) (fun e σ => G e σ⁻¹)}
  {z : p.Choice} {m : Model} {x : State} {e : ℕ} {w A a b η : ℝ}

namespace Window
variable {r : Track z e w⁻¹ m x} (h : Window r 1)

include h in
theorem launch (hx : X x = √(w⁻¹)) (hp : r.phase 0 = π)
    (hη : η ≤ 1) (hb : ∀ t, 0 ≤ t → Live m.field x t ∧ radius m x t < η) :
    Launch (radius m x) (G e w) w⁻¹ η ratio := by
  have hs := r.pos
  have h₀ : radius m x 0 = √(w⁻¹) := by rw [radius,r.data.start,hx]
  refine ⟨h₀,(fun t u => r.phase t = u),height (M p.L) w⁻¹,(w⁻¹)^(p.L+2),
    height_pos _ hs,pow_pos hs _,hp,?_⟩
  rintro t _ ht rfl _ _
  have hu (t) (ht : 0 ≤ t) : radius m x t ≤ 1 := (hb t ht).2.le.trans hη
  obtain ⟨b,hb',hl,hθ⟩ := h.advance ht (hb t ht).1 (fun t ht _ => hu t ht)
  have ht' := ht.trans hb'.le
  exact ⟨b,r.phase b,ht',rfl,r.active ht' hl,
    h.turn ht hb'.le hl hθ (fun t huv => hu t (ht.trans huv.1))⟩

end Window

namespace GeneralInput
variable (h : GeneralInput z e m)
include h

theorem starts (hf : LocallyLipschitz m.field) :
    Starts (evolution_lip hf m.field_zero) (G e) := by
  refine ⟨ratio,ratio_lower,fun η hη => ?_⟩
  filter_upwards [h.windows (le_refl 1),small_inverse z e] with w hw hz
  obtain ⟨x,r,hx,hp,_⟩ := h.data.launch h.c hz.1 hz.2 (sqrt_pos.mpr hz.1) π
  exact ⟨x,hx,fun hb => (hw x r).launch hx hp hη.2.le hb⟩

theorem arcs (hf : LocallyLipschitz m.field) :
    let f := evolution_lip hf m.field_zero
    RadialData f (fun x => (s m.c x)⁻¹) (G e) ∧ Starts f (G e) :=
  ⟨h.radial hf,h.starts hf⟩

end GeneralInput
end Stability.Isolation.Physical
