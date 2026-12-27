import Stability.AppendixC.ReturnTest
import Plane.CubeTaylorGrid

/-! Strict separation on the finite-dimensional rational grid is primitive
recursive. Subtract the coded vectors coordinate by coordinate and use the
sup norm before transporting the comparison to product coordinates. -/
namespace Stability.Period
open Plane Euler Scalar.Numeric

private abbrev Test := ℕ × ℕ × ℕ × ℕ

theorem cube_gap_pr (n : ℕ) : PrimrecPred (fun z : Test =>
    (z.2.2.1:ℝ)/z.2.2.2 < ‖Cube.pt n z.1 - Cube.pt n z.2.1‖) := by
  have hp := Primrec.fst (α := Test) (β := Fin n)
  have hi := Primrec.fin_app.comp ((Cube.unpack_pr n).comp (Primrec.fst.comp hp)) .snd
  have hj := Primrec.fin_app.comp
    ((Cube.unpack_pr n).comp (Primrec.fst.comp (Primrec.snd.comp hp))) .snd
  have hv : Primrec (fun z : Test => fun k : Fin n =>
      subQ (Cube.unpack n z.1 k) (Cube.unpack n z.2.1 k)) :=
    Primrec.fin_curry.mpr (subQ_pr.comp hi hj).to₂
  have hr : Primrec (fun z : Test => Net.rat z.2.2.1 z.2.2.2) :=
    Net.rat_pr.comp (Primrec.fst.comp (Primrec.snd.comp .snd))
      (Primrec.snd.comp (Primrec.snd.comp .snd))
  apply (Cube.norm_gt_pr hv hr ?_).of_eq
  · intro z
    simp only [Net.rat_val,sub_val]
    rfl
  intro z
  rw [Net.rat_val]
  positivity

theorem gap_grid_pr (n : ℕ) : PrimrecPred (fun z : Test =>
    (z.2.2.1:ℝ)/z.2.2.2 < ‖(Pad.Power.grid n).pt z.1 - (Pad.Power.grid n).pt z.2.1‖) := by
  apply (cube_gap_pr (n+2)).of_eq
  intro z
  change _ ↔ _ < ‖Pad.Power.point n z.1 - Pad.Power.point n z.2.1‖
  rw [Pad.Power.point,Pad.Power.point,← map_sub,LinearIsometryEquiv.norm_map]

theorem gap_grid (n : ℕ) : Gap (Pad.Power.grid n) :=
  (gap_grid_pr n).computablePred.to_re

end Stability.Period
