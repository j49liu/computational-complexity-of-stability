import Stability.Section08.TensorOrder
import Stability.Section08.TensorAction
import Stability.Section08.TensorSource

/-! # Data required of the original dynamics on the sphere -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

def Travels (T : V (Fin n) → V (Fin n)) (x : ℝ → V (Fin n)) : Prop :=
  ∀ t, sq (x t) = 1 ∧ HasDerivAt x (T (x t)) t

structure Sphere (n : ℕ) (J : Type) [Fintype J] where
  T : ℕ → V (Fin n) → V (Fin n)
  R : V (Fin n) → ℝ
  factors : ℕ → V (Fin n) → V J
  tform : ∀ i, RatForm (fun e x => T e x i)
  todd : ∀ e x, T e (-x) = -T e x
  fform : ∀ i, RatForm (fun e x => factors e x i)
  fodd : ∀ e x, factors e (-x) = -factors e x
  squares : ∀ e x, sq (factors e x) = R x
  through : ∀ e x, sq x = 1 → ∃ q, Travels (T e) q ∧ q 0 = x
  finite : ∀ e, Plane.Index.FiniteSection e → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x, sq x = 1 → ∀ a b : ℝ, a ≤ b → ∃ q : ℝ → V (Fin n),
      q b = x ∧ Travels (T e) q ∧ (∫ s in a..b, R (q s)) ≤ M
  infinite : ∀ e, ¬ Plane.Index.FiniteSection e → ∀ L : ℝ, ∃ q,
    Travels (T e) q ∧ ∃ t, 0 ≤ t ∧ L < ∫ s in (0:ℝ)..t, R (q s)

namespace Sphere
variable (S : Sphere n J)

theorem tangent (e : ℕ) (x : V (Fin n)) (hx : sq x = 1) : dot x (S.T e x) = 0 := by
  obtain ⟨q,hq,rfl⟩ := S.through e x hx
  have h := path_sq (hq 0).2
  have hc : (fun t => sq (q t)) = (fun _ : ℝ => (1:ℝ)) := funext fun t => (hq t).1
  rw [hc] at h
  linarith [h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))]

structure Lift (k : ℕ) where
  tangent : Code k S.T
  identity : Code k (fun (_ : ℕ) (x : V (Fin n)) => x)
  reward : Code k S.factors

theorem lift_exists : ∃ k, Nonempty (S.Lift k) := by
  obtain ⟨a,ha⟩ := eventual_order S.tform S.todd
  obtain ⟨b,hb⟩ := eventual_order (F := fun _ (x : V (Fin n)) => x)
    RatForm.coord (fun _ _ => rfl)
  obtain ⟨c,hc⟩ := eventual_order S.fform S.fodd
  let k := 2*(a+b+c)+1
  have ho : Odd k := ⟨a+b+c,rfl⟩
  obtain ⟨A⟩ := code_exists (ha k (by dsimp [k]; omega) ho)
  obtain ⟨B⟩ := code_exists (hb k (by dsimp [k]; omega) ho)
  obtain ⟨C⟩ := code_exists (hc k (by dsimp [k]; omega) ho)
  exact ⟨k,⟨⟨A,B,C⟩⟩⟩

end Sphere

end Stability.Uniform.Tensor

