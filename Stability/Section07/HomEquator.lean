import Stability.Section07.HomLocal
import Stability.Section07.HomPadFamily

/-! A true midpoint supplies a common nonzero direction for the
odd and even fields. The equator supplies a line of equilibria. -/
noncomputable section
namespace Stability.Homogeneous
open Set Real Radial.Lift.Transport
open Period.Routing.Chart.Segment

open Plane Plane.Pad.Power Radial Radial.Lift
variable {F T : E → E} {x : E} {y : ℝ → E} {k : ℕ}
variable {d : Countdown.Devices} {b : ℕ} {f : Panel.Symbol d.m d.H ≃ Stack.Letter b}
  {R η : ℝ} {N : Set U} {G : U → U} {o : CounterChart d f N G R η}
  {γ : ℝ → U} {a c : ℝ} {e r : ℕ}
variable {m : Marker o} {L : U → ℝ}

theorem Marker.ray_point (m : Marker o) :
    ∃ z, Ray (m.Q z) ∧ 0 < (logarithmic G m.Q z).im := by
  let s := o.net.site (Countdown.Midpoint.graph d).start
  let u : Bool → Stack.Word b := fun _ _ => 0
  have hn := (s.compact o.width.positive).2 (s.place_mem o.width (u := u))
  exact ⟨_,(m.ray _ hn).mp (o.true_hit u),m.positive _ hn (o.true_hit u)⟩

theorem Law.nonzero (h : Law m e L F k) :
    ∃ x, F x ≠ 0 ∧ last x • F x ≠ 0 := by
  obtain ⟨z,hr,hp⟩ := m.ray_point
  have hn : last (north z) ≠ 0 := by rw [last_north]; exact (inv_pos.mpr (section_pos z)).ne'
  have hd := (h.components (north_unit z) hn).1
  rw [point_north] at hd
  have hf : F (north z) ≠ 0 := by
    intro he
    apply (mul_pos (h.disk _ hr) hp).ne
    rw [← hd,drift,he]
    simp [Radial.dot,coord]
  exact ⟨_,hf,smul_ne_zero hn hf⟩

theorem equatorial (hz : ∀ x, last x = 0 → F x = 0) :
    NonisolatedZero F := by
  let x := Lift.inclusion (fun _ => 1)
  have hx : x ≠ 0 := by
    intro he
    have hu : coord x (Fin.castSucc (0:Fin 3)) = 1 := inclusion_coord _ _
    simp [he,coord] at hu
  exact NonisolatedZero.of_line hx (fun t =>
    hz _ (by rw [map_smul,show last x = 0 from inclusion_w (fun _ => 1),smul_zero]))

theorem Law.weighted_hom (h : Law m e L F k) :
    Homogeneous (k+1+1) (fun x => last x • F x) := by
  intro c x
  dsimp only
  rw [map_smul,h.hom,smul_eq_mul,smul_smul,smul_smul,pow_succ _ (k+1)]
  congr 1
  ring

end Stability.Homogeneous
