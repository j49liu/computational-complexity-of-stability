import Stability.Section08.TensorDerivative

/-! # Infinitesimal rotations of both blocks -/
noncomputable section
namespace Stability.Uniform.Tensor
open Set Filter Topology Real
open scoped BigOperators ContDiff
variable {ι J : Type} [Fintype ι] [Fintype J] {n k : ℕ}

abbrev Matrix (n : ℕ) := Fin n → Fin n → ℝ

def applyM (A : Matrix n) (x : V (Fin n)) : V (Fin n) := fun i => ∑ j, A i j * x j

def action (A : Matrix n) (y : State n k) : State n k :=
  Sum.elim (applyM A (core y))
    (fun w => ∑ j, ∑ i, A (w j) i * block y (Function.update w j i))

def rotate (v x : V (Fin n)) : Matrix n := fun i j => v i * x j - x i * v j

theorem rotate_skew (v x : V (Fin n)) (i j : Fin n) :
    rotate v x i j = -rotate v x j i := by unfold rotate; ring

theorem rotate_apply (v x : V (Fin n)) (h : dot x v = 0) (hx : sq x = 1) :
    applyM (rotate v x) x = v := by
  funext i
  have he : applyM (rotate v x) x i = v i * sq x - x i * dot x v := by
    simp only [applyM,rotate,sq,dot,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,hx,h]
  ring

def flipLetter (j : Fin k) : Word n k × Fin n ≃ Word n k × Fin n where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv := by rintro ⟨w,i⟩; simp
  right_inv := by rintro ⟨w,i⟩; simp

theorem cancel {J : Type} [Fintype J] (a : J ≃ J) (f : J → ℝ)
    (h : ∀ i, f (a i) = -f i) : ∑ i, f i = 0 := by
  have hs := Equiv.sum_comp a f
  simp only [h,Finset.sum_neg_distrib] at hs
  linarith

theorem action_tangent {A : Matrix n} (hs : ∀ i j, A i j = -A j i) (y : State n k) :
    dot y (action A y) = 0 := by
  have hx : dot (core y) (applyM A (core y)) = 0 := by
    let f (p : Fin n × Fin n) := core y p.1 * (A p.1 p.2 * core y p.2)
    have h := cancel (Equiv.prodComm _ _) f (by
      rintro ⟨i,j⟩
      change core y j * (A j i * core y i) = -(core y i * (A i j * core y j))
      rw [hs j i]
      ring)
    rw [Fintype.sum_prod_type] at h
    simpa only [dot,applyM,Finset.mul_sum,f] using h
  have hy (j : Fin k) :
      ∑ w : Word n k, ∑ i : Fin n, block y w *
        (A (w j) i * block y (Function.update w j i)) = 0 := by
    let f (p : Word n k × Fin n) :=
      block y p.1 * (A (p.1 j) p.2 * block y (Function.update p.1 j p.2))
    have h := cancel (flipLetter j) f (by
      rintro ⟨w,i⟩
      simp only [f,flipLetter,Equiv.coe_fn_mk,Function.update_self,Function.update_idem,
        Function.update_eq_self]
      rw [hs i (w j)]
      ring)
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [dot,Fintype.sum_sum_type]
  change dot (core y) (applyM A (core y)) +
    ∑ w, block y w * ∑ j, ∑ i, A (w j) i * block y (Function.update w j i) = 0
  rw [hx,zero_add]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => hy j

theorem action_path {x : ℝ → V (Fin n)} {t : ℝ} (σ : ℝ) (A : Matrix n)
    (h : HasDerivAt x (applyM A (x t)) t) :
    HasDerivAt (fun s => lift k σ (x s)) (action A (lift k σ (x t))) t := by
  apply hasDerivAt_pi.mpr
  rintro (i|w)
  · change HasDerivAt (fun s => half * x s i) (applyM A (core (lift k σ (x t))) i) t
    rw [lift_core]
    convert (hasDerivAt_pi.mp h i).const_mul half using 1
    simp only [applyM,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change HasDerivAt (fun s => σ * half * ∏ j, x s (w j))
    (∑ j, ∑ i, A (w j) i * block (lift k σ (x t)) (Function.update w j i)) t
  have hd := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun j s => x s (w j))
    (f' := fun j => applyM A (x t) (w j)) (fun j _ => hasDerivAt_pi.mp h (w j))
  convert hd.const_mul (σ * half) using 1
  simp only [lift_block,Pi.smul_apply,smul_eq_mul,mono_update,applyM,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Stability.Uniform.Tensor

