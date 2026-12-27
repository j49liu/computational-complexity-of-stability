import Stability.Section03.LSAdvance
import Stability.Section03.LSReparamLift
import Stability.Section03.LSInvariantFlow

/-! Lift the entire live interval of a nonstationary orbit. -/
noncomputable section
namespace Stability.Pulses.Word.Coded
open Plane Pad Power Filter Topology Real Set Stability.Pulses.Lie Coordinate Rows

variable {m D J d : ℕ} {P : MvPolynomial (Vars m) ℤ} {a : Rows.Axis m → ℕ}
    (A : Coded P a D J d)

theorem lifted (e : ℕ) {x : Space 2} {T : ℝ} (ht : 0 < T) (hz : Z x = T⁻¹)
    (hx : 0 < X x) (hb : ∀ p : Point, p input = (e:ℝ) → zSq p = T⁻¹ →
      0 < wSq p → 0 < chi (A.exponent e) p)
    (y : Chart) (hy : y.pt = Coding.atPoint e x) :
    ∃ θ φ, θ 0 = y.θ ∧ φ 0 = y.x.2 ∧
      Lifted A.Q (A.F (A.exponent e)) (A.exponent e) e ⟨T,ht⟩
        (fun u => Coding.atPoint e ((A.flow e).run x u)) {u | (A.flow e).live x u} θ φ := by
  obtain ⟨w,H,N,h⟩ := A.implements
  refine lift_interval (t := ⟨T,ht⟩) (p := fun u => Coding.atPoint e ((A.flow e).run x u))
    (e := e) (h (A.exponent e)) (A.live_open e x) (live_convex _ _) (fun _ _ => rfl)
    (fun s hs => (A.conserve hs).trans hz) (fun s hs => A.X_pos hx hs)
    (fun s hs => hb _ rfl ((A.conserve hs).trans hz) (A.X_pos hx hs))
    (fun s hs => A.raw_flow hs) ((A.flow e).initial x) y ?_
  simpa only [(A.flow e).start] using hy

end Stability.Pulses.Word.Coded
