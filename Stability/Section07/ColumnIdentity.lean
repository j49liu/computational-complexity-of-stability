import Stability.Section07.Columns

/-! Clearing the spherical denominators and identifying the time
change. The projection includes one factor of the physical radius. -/
noncomputable section
namespace Stability.Radial.Lift
open Plane Pad Power Euler Scalar Numeric
open Finset

variable {l J : ℕ}

namespace Columns

variable (C : Columns l J)

def unit (x : E) := (radius x)⁻¹ • x

def ambient (a : ℝ) (x : E) :=
  ∑ j ∈ range (4*J+1), (radius x^2)^j • C.A j a (unit x)

def rate (a : ℝ) (x : E) :=
  ∑ j ∈ range (4*J+1), (radius x^2)^j * C.B j a (unit x)

def tangent (p : ℕ) (a : ℝ) (x : E) :=
  ∑ j ∈ range (4*J+1), (radius x^2)^(p+j) • C.stem j a x

def exponent (l p : ℕ) := 2*(l+1+p)

theorem project_smul (x y : E) (c : ℝ) :
    project x (c • y) = c • project x y := by
  have hh : dot x (c • y) = c * dot x y := by
    simp only [dot,coord,map_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [project,project,hh,mul_div_assoc,smul_sub,smul_smul,smul_smul,smul_smul,
    mul_comm (radius x) c]

theorem project_sum {ι : Type} (x : E) (s : Finset ι) (Y : ι → E) :
    project x (∑ i ∈ s, Y i) = ∑ i ∈ s, project x (Y i) := by
  classical
  have hadd (u v : E) : dot x (u+v) = dot x u + dot x v := by
    simp [dot,coord,mul_add,Finset.sum_add_distrib]
  induction s using Finset.induction_on with
  | empty => simp [project,dot,coord]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp only [project,hadd,smul_add,add_div,add_smul]
    abel

theorem stem_eq (j : ℕ) (a : ℝ) (x : E) :
    C.stem j a x = radius x • project x (C.A j a x) := by
  by_cases hx : x = 0
  · simp [hx,stem,radius_zero]
  rw [stem,project,smul_sub,smul_smul,smul_smul,sq,mul_div_cancel₀ _ (radius_pos hx).ne']

theorem tangent_eq (p : ℕ) (a : ℝ) (x : E) :
    C.tangent p a x = radius x ^ exponent l p • project x (C.ambient a x) := by
  rw [ambient,project_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [unit,(C.column j).scale,project_smul,project_smul,C.stem_eq]
  simp only [smul_smul]
  congr 1
  by_cases hx : x = 0
  · simp [hx,radius_zero,zero_pow (by unfold exponent; omega : exponent l p ≠ 0)]
  have hr := radius_pos hx
  rw [inv_pow,exponent,pow_mul,pow_add _ (l+1) p,pow_add _ p j,← pow_mul _ 2 (l+1),
    show 2*(l+1) = 2*l+1+1 by omega,pow_succ _ (2*l+1)]
  field_simp

theorem part_sum (p : ℕ) (a : ℝ) (x : E) :
    (∑ j ∈ range (4*J+1), C.part p j a x) =
      C.tangent p a x + (radius x ^ exponent l p * C.rate a x) • x := by
  rw [rate,tangent,Finset.mul_sum,sum_smul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [part,smul_add,smul_smul,unit,(C.scalar j).scale]
  congr 2
  by_cases hx : x = 0
  · simp [hx,radius_zero,zero_pow (by unfold exponent; omega : exponent l p ≠ 0)]
  have hr := radius_pos hx
  rw [inv_pow,exponent,pow_mul,pow_add _ (l+1) p,pow_succ _ l,pow_mul (radius x) 2 l
    |>.symm,pow_add _ p j]
  field_simp

theorem loss_eq (p k : ℕ) (γ : ℚ) (a : ℝ) (x : E) :
    loss l p k γ a x = -(radius x ^ exponent l p * (γ:ℝ) * (radius x^2)^k) • x := by
  rw [loss,exponent,pow_mul,pow_add]
  congr 1
  ring

theorem field_eq (p k : ℕ) (γ : ℚ) (i : Option (Fin 4)) (a : ℝ) (x : E) :
    C.field p k γ i a x = radius x ^ exponent l p •
      (parity k J i x • project x (C.ambient a x) +
        (C.rate a x - (γ:ℝ)*((radius x^2)^(k-4*J)+(radius x^2)^k)) • x) := by
  have hb (u : Fin 4) : (∑ j ∈ range (4*J+1), C.boost p k u j a x) =
      (coord x u ^ (2*k+1-8*J)/100) • C.tangent p a x := by
    rw [tangent,Finset.smul_sum]
    rfl
  rw [field.eq_def,plain,basic,C.part_sum,loss_eq,loss_eq]
  cases i with
  | none =>
    simp only [C.tangent_eq,parity,one_smul]
    module
  | some u =>
    simp only [hb,C.tangent_eq,parity]
    module

theorem field_factor (p k : ℕ) (γ : ℚ) (i : Option (Fin 4)) (a : ℝ) (x : E) :
    C.field p k γ i a x = (radius x^2)^p • C.field 0 k γ i a x := by
  rw [C.field_eq,C.field_eq,smul_smul,exponent,exponent,pow_mul,pow_add,add_zero,pow_mul,
    mul_comm ((radius x^2)^(l+1))]

end Columns
end Stability.Radial.Lift
