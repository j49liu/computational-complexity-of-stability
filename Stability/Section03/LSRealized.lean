import Stability.Section03.LSLaunch
import Stability.Section03.LSCrossingsPassage

/-! The section conditions for a maximal polynomial evolution. -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
    (A : Coded P a D J d)

theorem physical_returns (e : ℕ) : Returns (test P a D e) J (A.flow e) X := by
  refine ⟨continuous_X,X_zero,A.bound e,A.passage e,?_⟩
  intro δ hδ
  filter_upwards [seed_small hδ,A.crossings e,A.launch_step e,boost_ring (A.exponent e) e]
    with T hseed h hs hb
  have hx : 0 < X (seed T) := by rw [seed_X h.pos]; exact inv_pos.mpr h.pos
  refine ⟨seed T,c^A.M,(T^A.B)⁻¹,hseed,hx.le,A.scale,h.step,?_⟩
  intro hl
  obtain ⟨θ,φ,hθ,hφ,hL⟩ :=
    A.lifted e h.pos (seed_Z h.pos) hx hb (seed_chart e h.pos) rfl
  exact hs h _ _ θ φ hL (fun _ hu => hl _ hu) hθ hφ (fun _ _ => rfl)
    (fun u hu => (A.conserve (hl u hu)).trans (seed_Z h.pos))
    (by rw [(A.flow e).start]; exact seed_X h.pos)

theorem sections : Sections A :=
  fun e => ⟨A.flow e,X,A.realizes e,A.physical_returns e⟩

end Stability.Pulses.Word.Coded

namespace Stability.Pulses.Word

theorem pulse_family : ∃ d₀, ∀ d ≥ d₀, PulseConstruction 2 d := by
  obtain ⟨_,_,_,_,_,d₀,A,_,_,h⟩ := reduce_to_sections
  exact ⟨d₀,fun d hd => h d hd (A d hd).sections⟩

end Stability.Pulses.Word
