import Stability.Section03.LSProduce

/-! Synthesis of the primitive fields with arbitrarily many factors of
elapsed time. The angular sine and cosine require just the simple shear
and radial operations. -/
noncomputable section
namespace Stability.Pulses.Word
open Stability.Pulses.Lie Real

def basicField (k : Kind) : Family := fun _ _ => k.field

theorem kindDiff (k : Kind) (x : State) : DifferentiableAt ℝ k.field x := by
  cases k <;> unfold Kind.field <;> fun_prop

theorem kindJac (k : Kind) (x v : State) :
    fderiv ℝ k.field x v =
      v.1 • (deriv (fun z => (k.field (z,x.2)).1) x.1,
        deriv (fun z => (k.field (z,x.2)).2) x.1) +
      v.2 • (deriv (fun z => (k.field (x.1,z)).1) x.2,
        deriv (fun z => (k.field (x.1,z)).2) x.2) := by
  rw [← dRad (kindDiff k x),← dAng (kindDiff k x),← map_add]
  congr 1
  ext <;> simp

theorem scaledBasic (k : Kind) {a : Factor} (h : Legal a) :
    Realizes (scale (basicField k) a 1) := by
  refine (basic k h).congr ?_
  intros; simp [scale,basicField,mul_comm]

theorem eigen (k : Kind) (he : comm (basicField k) (basicField .lin) = basicField k ∨
    comm (basicField .lin) (basicField k) = basicField k) :
    Produces (basicField k) := by
  refine ⟨1,?_⟩
  intro n hn a ha
  induction n, hn using Nat.le_induction with
  | base => exact scaledBasic k ha
  | succ n hn ih =>
    rcases he with he|he
    · have hh := comm_scale (U := basicField k) (V := basicField .lin)
        (fun _ _ => kindDiff k) (fun _ _ => kindDiff .lin) ih (scaledBasic .lin legal_one)
      rw [he] at hh
      exact hh.congr (by intros; simp [scale])
    · have hh := comm_scale (U := basicField .lin) (V := basicField k)
        (fun _ _ => kindDiff .lin) (fun _ _ => kindDiff k) (scaledBasic .lin legal_one) ih
      rw [he,Nat.add_comm 1] at hh
      exact hh.congr (by intros; simp [scale])

theorem radial : Produces (basicField .rad) := by
  apply eigen; left
  funext e t x; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]

theorem rsin : Produces (basicField .sin) := by
  apply eigen; left
  funext e t x; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]

theorem rcos : Produces (basicField .cos) := by
  apply eigen; left
  funext e t x; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]

theorem quad : Produces (basicField .quad) := by
  apply eigen; right
  funext e t x; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]; ring

theorem shear : Produces (basicField .shear) := by
  apply eigen; right
  funext e t x; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]

theorem linear : Produces (basicField .lin) := by
  refine ((radial.comm quad).scale (Legal.base (Laurent.rat (1/2))) 0).congr ?_
  intros; ext <;> simp [scale,comm,bracket,basicField,kindJac,Kind.field]

theorem rot : Produces (basicField .rot) := by
  refine (radial.comm shear).congr ?_
  intros; ext <;> simp [comm,bracket,basicField,kindJac,Kind.field]

theorem angularSin : Produces (fun _ _ x => (0,Real.sin x.2)) := by
  have h := (rcos.comm quad).scale (Legal.base (Laurent.rat (1/2))) 0
  refine ((rsin.comm shear).add h).congr ?_
  intros; ext <;> simp [scale,comm,bracket,basicField,kindJac,Kind.field]; ring

theorem angularCos : Produces (fun _ _ x => (0,Real.cos x.2)) := by
  have h := (rsin.comm quad).scale (Legal.base (Laurent.rat (-1/2))) 0
  refine ((rcos.comm shear).add h).congr ?_
  intros; ext <;> simp [scale,comm,bracket,basicField,kindJac,Kind.field]; ring

end Stability.Pulses.Word
