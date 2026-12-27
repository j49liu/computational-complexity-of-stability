import Stability.Section08.TensorBounds
import Stability.Section08.TensorCoercive

/-! # Rational formulas for the normal correction -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype J] {n k : ℕ}

namespace RatForm

variable {f g : ℕ → V ι → V J}

theorem squares (h : ∀ i, RatForm (fun e x => f e x i)) :
    RatForm (fun e x => sq (f e x)) := by
  unfold sq
  exact sum (F := fun i e x => f e x i ^ 2) fun i => (h i).pow 2

theorem pair (hf : ∀ i, RatForm (fun e x => f e x i)) (hg : ∀ i, RatForm (fun e x => g e x i)) :
    RatForm (fun e x => dot (f e x) (g e x)) := by
  unfold dot
  exact sum (F := fun i e x => f e x i * g e x i) fun i => (hf i).mul (hg i)

theorem constraint (a : Constraint n k) : RatForm (fun _ (x : State n k) => rel x a) := by
  rcases a with _|⟨w,j,i⟩
  · exact (squares (f := fun _ => core) (fun i => coord (Sum.inl i))).sub
      (squares (f := fun _ => block) (fun w => coord (Sum.inr w)))
  · exact ((coord (Sum.inl i)).mul (coord (Sum.inr w))).sub
      ((coord (Sum.inl (w j))).mul (coord (Sum.inr (Function.update w j i))))

theorem cost : RatForm (fun _ (x : State n k) => penalty x) :=
  squares (f := fun _ => rel) constraint

theorem linearized {d : ℕ → State n k → State n k}
    (h : ∀ i, RatForm (fun e x => d e x i)) (a : Constraint n k) :
    RatForm (fun e x => dr x (d e x) a) := by
  rcases a with _|⟨w,j,i⟩
  · exact (two.mul (pair (f := fun _ => core) (g := fun e x => core (d e x))
      (fun i => coord (Sum.inl i)) (fun i => h (Sum.inl i)))).sub
      (two.mul (pair (f := fun _ => block) (g := fun e x => block (d e x))
      (fun w => coord (Sum.inr w)) (fun w => h (Sum.inr w))))
  · let v := Function.update w j i
    exact (((h (Sum.inl i)).mul (coord (Sum.inr w))).add ((coord (Sum.inl i)).mul (h (Sum.inr w)))).sub
      (((h (Sum.inl (w j))).mul (coord (Sum.inr v))).add ((coord (Sum.inl (w j))).mul (h (Sum.inr v))))

theorem gradient (i : Axis n k) : RatForm (fun _ (x : State n k) => grad x i) := by
  simp only [grad,penalty_deriv]
  have h (j : Axis n k) : RatForm (fun _ (_ : State n k) => (Pi.single i 1 : State n k) j) := by
    rw [Pi.single_apply]
    split
    · exact one
    · exact zero
  exact two.mul (pair (f := fun _ => rel) (g := fun _ x => dr x (Pi.single i 1))
    constraint (linearized (d := fun _ _ => Pi.single i 1) h))

theorem correction (i : Axis n k) : RatForm (fun _ (x : State n k) => normal x i) :=
  (gradient i).sub ((four.mul cost).mul (coord i))

end RatForm

theorem normal_bound (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : State n k, sq y = 1 → penalty y ≤ 1/4 →
      ‖normal y‖ ≤ C * √(penalty y) := by
  obtain ⟨b,_,hb⟩ := family_bound (f := fun _ (x : State n k) => normal x) RatForm.correction
  refine ⟨b 0 * distanceConst n k,mul_nonneg (hb 0).1 distanceConst_pos.le,fun y hy hw => ?_⟩
  obtain ⟨p,hp,hn⟩ := near hy hw
  obtain ⟨h₁,_,h₂,h₃⟩ := on_sheet hp
  have he : normal p = 0 := by simp [normal,h₂,h₃]
  have hl := (hb 0).2 y p (unit_norm hy) (unit_norm h₁)
  rw [he,sub_zero] at hl
  rw [mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left hn (hb 0).1)

end Stability.Uniform.Tensor
