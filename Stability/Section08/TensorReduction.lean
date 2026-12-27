import Stability.Section08.TensorRotation

/-! # Reduction from polynomial sphere dynamics with squared rewards -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

omit [Fintype J] in
theorem Code.read_form {F : ℕ → V (Fin n) → V J} (L : Code k F) (i : J) :
    RatForm (fun e (y : State n k) => L.value e (block y) i) :=
  (L.poly i).comp (z := fun _ => block) (fun w => RatForm.coord (Sum.inr w))

namespace Sphere.Lift
variable {S : Sphere n J} (B : S.Lift k)

theorem polyP : RatForm B.P :=
  RatForm.two.mul (RatForm.squares (f := fun e y => B.reward.value e (block y)) B.reward.read_form)

theorem polyM (i j : Fin n) : RatForm (fun e y => B.matrix e y i j) :=
  RatForm.two.mul (((B.tangent.read_form i).mul (B.identity.read_form j)).sub
    ((B.identity.read_form i).mul (B.tangent.read_form j)))

theorem polyD (i : Axis n k) : RatForm (fun e y => B.D e y i) := by
  rcases i with i|w
  · exact RatForm.sum (s := Finset.univ) fun j =>
      (B.polyM i j).mul (RatForm.coord (Sum.inl j))
  · exact RatForm.sum (s := Finset.univ) fun j : Fin k =>
      RatForm.sum (s := Finset.univ) fun i =>
        (B.polyM (w j) i).mul (RatForm.coord (Sum.inr (Function.update w j i)))

def dynamics : Dynamics n k where
  D := B.D
  P := B.P
  cubic := B.cubic
  quadratic := B.quadratic
  polyD := B.polyD
  polyP := B.polyP
  tangent := B.orthogonal
  invariant := B.invariant
  nonneg := B.nonneg
  finite := by
    intro e he
    obtain ⟨M,hM,h⟩ := S.finite e he
    refine ⟨M,hM,?_⟩
    rintro p ⟨σ,x,hσ,hx,rfl⟩ a b hab
    obtain ⟨q,hb,hq,hI⟩ := h x hx a b hab
    refine ⟨fun t => lift k σ (q t),congrArg (lift k σ) hb,B.trajectory hσ hq,?_⟩
    simp_rw [fun t => B.lifted_P e hσ (hq t).1]
    exact hI
  infinite := by
    intro e he L
    obtain ⟨q,hq,t,ht,hI⟩ := S.infinite e he L
    have h₁ : (1:ℝ)^2 = 1 := by norm_num
    refine ⟨fun s => lift k 1 (q s),B.trajectory h₁ hq,t,ht,?_⟩
    simp_rw [fun s => B.lifted_P e h₁ (hq s).1]
    exact hI

end Sphere.Lift

theorem Sphere.source (S : Sphere n J) (hn : 2 ≤ n) : ∃ m, Balance.Source m := by
  obtain ⟨k,⟨B⟩⟩ := S.lift_exists
  exact B.dynamics.source hn

end Stability.Uniform.Tensor

