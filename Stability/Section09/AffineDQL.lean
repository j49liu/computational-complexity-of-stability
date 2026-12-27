import Stability.Section09.AffineInstance
import Stability.Section09.SLL.HGAS.Arithmetic.DQLNonzeroLinearAugmentation

/-! # A fixed family for the ordinary-time detector

Duplicating variables supplies a nonzero linear column for each variable.
The new rows are independent of both inputs.
-/
noncomputable section
namespace Stability.Reward.Arithmetic
open MvPolynomial
variable {ι J K : Type}

open HGAS DQLNonzeroLinearAugmentation Rates.Universal

variable {r v : ℕ}

def extend (v : ℕ) (x : Fin r → ℤ) (i : Fin (r + v)) : ℤ :=
  match finSumFinEquiv.symm i with
  | Sum.inl j => x j
  | Sum.inr _ => 0

def vary (D : DQLSystem r v) (a b : Fin r → ℤ) (e n : ℤ) : DQLSystem r v :=
  {D with rhs := fun i => D.rhs i + e * a i + n * b i}

theorem vary_augment (D : DQLSystem r v) (a b : Fin r → ℤ) (e n : ℤ) :
    vary (augment D) (extend v a) (extend v b) e n = augment (vary D a b e n) := by
  unfold vary augment
  congr 1
  funext i
  change extend v D.rhs i + e * extend v a i + n * extend v b i =
    extend v (fun j => D.rhs j + e * a j + n * b j) i
  unfold extend
  cases finSumFinEquiv.symm i <;> simp

structure Instance (r v : ℕ) where
  base : DQLSystem r v
  a : Fin r → ℤ
  b : Fin r → ℤ
  positive : 0 < v
  columns : HasNonzeroLinearColumn base
  correct : ∀ e j : ℕ, (vary base a b e (j+1)).Solvable ↔ U e j

theorem instance_exists : ∃ r v, Nonempty (Instance r v) := by
  obtain ⟨v,r,T,hv,h⟩ := affine_index
  let D : DQLSystem r v := ⟨T.A,T.B,T.c⟩
  refine ⟨r+v,v+v,⟨⟨augment D,extend v T.a,extend v T.b,by omega,
    augment_hasNonzeroLinearColumn _,fun e j => ?_⟩⟩⟩
  rw [vary_augment,augment_solvable_iff]
  exact h e j

def Instance.system (I : Instance r v) := vary I.base I.a I.b

theorem Instance.has_columns (I : Instance r v) (e n : ℤ) :
    HasNonzeroLinearColumn (I.system e n) := I.columns

theorem Instance.unsolvable (I : Instance r v) (e j : ℕ) :
    ¬(I.system e (j+1)).Solvable ↔ ¬U e j := not_congr (I.correct e j)

end Stability.Reward.Arithmetic
