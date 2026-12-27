import Stability.Section08.Direction

/-! # Real coordinates for the angular equation

The complex coordinates give two real components each. The inverse
map recombines them, so the Euclidean sum of squares agrees with the
mass used on the sphere. -/
noncomputable section
namespace Stability.Uniform.Direction
open Base

inductive Coordinate (k : ℕ) where
  | zre
  | zim
  | yre (j : Fin k)
  | yim (j : Fin k)
  | u (j : Fin k)
  | w
  | ξ
  | η
  deriving DecidableEq

private def enumerate (k : ℕ) : ((Fin k ⊕ Fin k ⊕ Fin k) ⊕ Fin 5) ≃ Coordinate k where
  toFun := Sum.elim (Sum.elim Coordinate.yre (Sum.elim Coordinate.yim Coordinate.u))
    ![.zre,.zim,.w,.ξ,.η]
  invFun
    | .zre => .inr 0
    | .zim => .inr 1
    | .yre i => .inl (.inl i)
    | .yim i => .inl (.inr (.inl i))
    | .u i => .inl (.inr (.inr i))
    | .w => .inr 2
    | .ξ => .inr 3
    | .η => .inr 4
  left_inv := by
    rintro ((i|i|i)|j)
    · rfl
    · rfl
    · rfl
    · fin_cases j <;> rfl
  right_inv := by intro i; cases i <;> rfl

instance (k : ℕ) : Fintype (Coordinate k) := Fintype.ofEquiv _ (enumerate k)

theorem card_coordinate (k : ℕ) : Fintype.card (Coordinate k) = 3*k+3+2 := by
  rw [← Fintype.card_congr (enumerate k)]
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

def index (k : ℕ) : Coordinate k ≃ Fin (3*k+3+2) :=
  Fintype.equivFinOfCardEq (card_coordinate k)

variable {k : ℕ}

def read (x : Direction k) : Coordinate k → ℝ
  | .zre => x.1.1.re
  | .zim => x.1.1.im
  | .yre j => (x.1.2.1 j).re
  | .yim j => (x.1.2.1 j).im
  | .u j => x.1.2.2.1 j
  | .w => x.1.2.2.2
  | .ξ => x.2.1
  | .η => x.2.2

private def assemble (a : Coordinate k → ℝ) : Direction k :=
  ((⟨a .zre,a .zim⟩,fun j => ⟨a (.yre j),a (.yim j)⟩,fun j => a (.u j),a .w),a .ξ,a .η)

def frame (k : ℕ) : Direction k ≃L[ℝ] (Fin (3*k+3+2) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => read x ((index k).symm i)
      invFun := fun y => assemble (y ∘ index k)
      left_inv := by
        intro x
        simp [assemble,read]
      right_inv := by
        intro y
        funext i
        obtain ⟨c,rfl⟩ := (index k).surjective i
        simp only [Equiv.symm_apply_apply]
        cases c <;> rfl
      map_add' := by
        intro x y
        funext i
        rw [Pi.add_apply]
        cases (index k).symm i <;> rfl
      map_smul' := by
        intro c x
        funext i
        simp only [RingHom.id_apply,Pi.smul_apply]
        cases (index k).symm i <;> simp [read] }

theorem frame_apply (x : Direction k) (i : Coordinate k) : frame k x (index k i) = read x i := by
  change read x ((index k).symm (index k i)) = _
  rw [Equiv.symm_apply_apply]

theorem frame_mass (x : Direction k) : (∑ i, frame k x i ^ 2) = mass x := by
  rw [← Equiv.sum_comp (index k)]
  simp only [frame_apply]
  rw [← Equiv.sum_comp (enumerate k)]
  simp only [Fintype.sum_sum_type,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
    enumerate,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,read,Matrix.cons_val_zero,
    Matrix.cons_val_succ,mass,energy,alpha,X,B,Complex.sq_norm,Complex.normSq_apply,
    Finset.sum_add_distrib,← pow_two]
  ring

end Stability.Uniform.Direction

