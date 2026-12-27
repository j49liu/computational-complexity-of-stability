import Stability.Section07.Layers

/-! The radial construction in four coordinates. The column A has
spherical degree 2l+1. The scalar column B has degree 2l and includes
the rational multiplier λ. The time exponent is 2(l+1+p). -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Finset

structure Columns (l J : ℕ) where
  A : ℕ → Family
  B : ℕ → ScalarFamily
  column : ∀ j, VectorForm (2*l+1) (A j)
  scalar : ∀ j, Form (2*l) (B j)

variable {l J : ℕ}

namespace Columns

variable (C : Columns l J)

def stem (j : ℕ) (a : ℝ) (x : E) :=
  radius x ^ 2 • C.A j a x - dot x (C.A j a x) • x

def part (p j : ℕ) (a : ℝ) (x : E) :=
  (radius x ^ 2)^(p+j) •
    (C.stem j a x + (radius x ^ 2 * C.B j a x) • x)

def boost (p k : ℕ) (i : Fin 4) (j : ℕ) (a : ℝ) (x : E) :=
  (coord x i ^ (2*k+1-8*J) / 100) • ((radius x ^ 2)^(p+j) • C.stem j a x)

def loss (l p k : ℕ) (γ : ℚ) (_ : ℝ) (x : E) :=
  (- (γ:ℝ) * (radius x ^ 2)^(l+1+p+k)) • x

def basic (p k : ℕ) (γ : ℚ) (a : ℝ) (x : E) :=
  (∑ j ∈ range (4*J+1), C.part p j a x) + loss l p (k-4*J) γ a x

def plain (p k : ℕ) (γ : ℚ) (a : ℝ) (x : E) :=
  loss l p k γ a x + C.basic p k γ a x

def field (p k : ℕ) (γ : ℚ) (i : Option (Fin 4)) (a : ℝ) (x : E) :=
  C.plain p k γ a x +
    match i with
    | none => 0
    | some u => ∑ j ∈ range (4*J+1), C.boost p k u j a x

def order (l p k : ℕ) := 2*(l+1+p+k)+1

theorem stem_form (j : ℕ) : VectorForm (2*l+3) (C.stem j) := by
  have h := C.column j
  have h₁ := VectorForm.smul Form.square h
  have h₂ := VectorForm.smul h.inner VectorForm.identity
  rw [show 2+(2*l+1) = 2*l+3 by omega] at h₁
  rw [show 1+(2*l+1)+1 = 2*l+3 by omega] at h₂
  exact h₁.sub h₂

theorem part_form (p j : ℕ) : VectorForm (order l p j) (C.part p j) := by
  have h := VectorForm.smul (Form.square.mul (C.scalar j)) VectorForm.identity
  rw [show 2+2*l+1 = 2*l+3 by omega] at h
  rw [show order l p j = 2*(p+j)+(2*l+3) by unfold order; omega]
  exact VectorForm.smul (Form.square.pow _) ((C.stem_form j).add h)

theorem boost_form (p k : ℕ) (i : Fin 4) (j : ℕ) :
    VectorForm (2*k+1-8*J+order l p j) (C.boost p k i j) := by
  have h := ((Form.axis i).pow (2*k+1-8*J)).mul (Form.rat (1/100))
  simp only [one_mul,add_zero,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,mul_one_div] at h
  rw [show order l p j = 2*(p+j)+(2*l+3) by unfold order; omega]
  exact VectorForm.smul h (VectorForm.smul (Form.square.pow _) (C.stem_form j))

theorem loss_form (l p k : ℕ) (γ : ℚ) : VectorForm (order l p k) (loss l p k γ) := by
  have h := (Form.rat γ).neg.mul (Form.square.pow (l+1+p+k))
  rw [zero_add] at h
  exact VectorForm.smul h VectorForm.identity

theorem stem_ne {a : ℝ} {j : ℕ} {x : E} {w : Fin 4}
    (hw : coord x w ≠ 0) (hz : coord (C.A j a x) w = 0) (hn : C.A j a x ≠ 0) :
    C.stem j a x ≠ 0 := by
  have hx : x ≠ 0 := fun he => hw (by simp [he,coord])
  have hr := radius_pos hx
  have he : C.stem j a x = radius x • project x (C.A j a x) := by
    rw [stem,project,smul_sub,smul_smul,smul_smul,sq,mul_div_cancel₀ _ hr.ne']
  rw [he]
  exact smul_ne_zero hr.ne' fun h => hn (project_zero hz hw h)

end Columns
end Stability.Radial.Lift
