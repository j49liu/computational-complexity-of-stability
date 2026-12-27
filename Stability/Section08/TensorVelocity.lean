import Stability.Section08.TensorClock
import Stability.Section08.OddLS

/-! # Polynomial coordinates for the time-changed dynamics -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

namespace BaseFlow
open Direction Base
variable {D : ℕ} {P : MvPolynomial (Fin k) ℤ} {q : ℝ → Direction k} {j : Fin k}
  {F : ℕ → MvPolynomial (Fin k) ℤ} {Q : MvPolynomial (Option (Fin k)) ℤ}

abbrev Coords (k : ℕ) := V (Fin (3*k+3+2))

def velocity (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Coords k) :=
  let y := (frame k).symm x
  frame k (speed y • tangent D P y)

def reward (D : ℕ) (j : Fin k) (x : Coords k) :=
  let y := (frame k).symm x
  speed y * rate D j y

theorem velocity_at (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (x : Direction k) :
    velocity D P (frame k x) = speed x • frame k (tangent D P x) := by
  simp [velocity]

theorem reward_at (D : ℕ) (j : Fin k) (x : Direction k) :
    reward D j (frame k x) = speed x * rate D j x := by simp [reward]

theorem as_rat {f : ℕ → Direction k → ℝ} (h : Form f) :
    RatForm (fun e x => f e ((frame k).symm x)) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun e x => ?_⟩
  simpa only [ContinuousLinearEquiv.apply_symm_apply,run,eval] using hp e ((frame k).symm x)

theorem velocity_form (h : Family D F Q) (i : Fin (3*k+3+2)) :
    RatForm (fun e x => velocity D (F e) x i) := by
  obtain ⟨l,rfl⟩ := (index k).surjective i
  simp only [velocity,map_smul,Pi.smul_apply,smul_eq_mul,frame_apply]
  exact as_rat (Form.scaled_tangent h l)

theorem velocity_odd (D : ℕ) (P : MvPolynomial (Fin k) ℤ) (j : Fin k) (x : Coords k) :
    velocity D P (-x) = -velocity D P x := by
  obtain ⟨u,rfl⟩ := (frame k).surjective x
  have hs : speed (-u) = speed u := by simp [speed]
  have hr : rate D j (-u) = rate D j u := by simp [rate,X,output,alpha,B]
  have ho := Direction.odd D P j u
  rw [cleared,cleared,hs,hr,smul_add,smul_neg,smul_neg,smul_add,neg_add] at ho
  have hh := add_right_cancel ho
  rw [← map_neg,velocity_at,velocity_at]
  simpa only [map_smul,map_neg,hs] using congrArg (frame k) hh

theorem reward_cont (D : ℕ) (j : Fin k) : Continuous (reward D j) := by
  have h := (as_rat (Form.angular.mul (Form.radial D j))).smooth 0
  exact h.continuous

theorem unit (x : Direction k) : sq (frame k x) = mass x := frame_mass x

end BaseFlow

end Stability.Uniform.Tensor
