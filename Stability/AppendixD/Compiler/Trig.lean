import Stability.AppendixD.Compiler.Angles
import Stability.AppendixD.Clock.Polynomial
import Stability.AppendixD.Offsets.Laurent

/-! # Real and imaginary parts of the two doubled angles -/
noncomputable section
namespace Stability.Isolation.Compiler.AngularPoly
open Plane Pad Power Scalar Numeric Stability.Isolation.Geometry Real

variable {c : ℕ → QCode}

private theorem left {f : (Fin 2 → ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : Sphere (fun _ x => f x.1 / X x))
    (he : ∀ r t, 0 < r → f (circle r (t/2)) / r^2 = g t) :
    AngularPoly c (fun _ _ t _ => g t) := by
  refine ⟨1,_,hf.mul (Sphere.one.sub Sphere.ratio),fun e z w t u hz hw => ?_⟩
  let x := doubledPoint z w t u
  have hx : Z x = z^2 := Z_point _ _ _ _
  change f (circle z (t/2)) / X x * (1-a x) = mask x^1 * g t
  rw [pow_one,mask,← he z t hz,a,hx]
  have hp : 0 < X x := by unfold X; rw [hx]; exact add_pos_of_pos_of_nonneg (by positivity) (W_nonneg _)
  field_simp

private theorem right {f : (Fin 2 → ℝ) → ℝ} {g : ℝ → ℝ}
    (hf : Sphere (fun _ x => f x.2 / X x))
    (he : ∀ r t, 0 < r → f (circle r (t/2)) / r^2 = g t) :
    AngularPoly c (fun _ _ _ t => g t) := by
  refine ⟨1,_,hf.mul Sphere.ratio,fun e z w t u hz hw => ?_⟩
  let x := doubledPoint z w t u
  have hx : W x = w^2 := W_point _ _ _ _
  have hn : x ≠ 0 := by intro h; rw [h,W_zero] at hx; exact (sq_pos_of_pos hw).ne hx
  have hp := X_pos hn
  change f (circle w (u/2)) / X x * a x = mask x^1 * g u
  rw [pow_one,mask,← he w u hw,complementary hn,hx]
  field_simp

theorem cos_t : AngularPoly c (fun _ _ t _ => cos t) := by
  apply left (f := fun z => z 0 ^ 2 - z 1 ^ 2) _ (fun r t hr => (doubled hr t).1)
  exact ((Sphere.mon ((2,0),0) 1 (by simp [degree])).sub
    (Sphere.mon ((0,2),0) 1 (by simp [degree]))).congr
      (fun _ _ _ => by simp [monomial,sub_div])

theorem sin_t : AngularPoly c (fun _ _ t _ => sin t) := by
  apply left (f := fun z => 2*z 0*z 1) _ (fun r t hr => (doubled hr t).2)
  exact ((Sphere.rat 2).mul (Sphere.mon ((1,1),0) 1 (by simp [degree]))).congr
    (fun _ _ _ => by simp [monomial]; ring)

theorem cos_u : AngularPoly c (fun _ _ _ t => cos t) := by
  apply right (f := fun z => z 0 ^ 2 - z 1 ^ 2) _ (fun r t hr => (doubled hr t).1)
  exact ((Sphere.mon ((0,0),![2,0]) 1 (by simp [degree,Fin.sum_univ_two])).sub
    (Sphere.mon ((0,0),![0,2]) 1 (by simp [degree,Fin.sum_univ_two]))).congr
      (fun _ _ _ => by simp [monomial,Fin.prod_univ_two,sub_div])

theorem sin_u : AngularPoly c (fun _ _ _ t => sin t) := by
  apply right (f := fun z => 2*z 0*z 1) _ (fun r t hr => (doubled hr t).2)
  exact ((Sphere.rat 2).mul
    (Sphere.mon ((0,0),![1,1]) 1 (by simp [degree,Fin.sum_univ_two]))).congr
      (fun _ _ _ => by simp [monomial,Fin.prod_univ_two]; ring)

theorem cos_two_u : AngularPoly c (fun _ _ _ t => cos (2*t)) :=
  ((cos_u.pow 2).sub (sin_u.pow 2)).congr fun _ _ _ _ => (cos_two_mul' _).symm

theorem trig (P : Clock.Grid.TrigPoly) :
    AngularPoly c (fun _ _ t _ => Clock.Grid.read t P) := by
  induction P using MvPolynomial.induction_on with
  | C q => simpa using rat (c := c) q
  | add P Q a b => simpa only [map_add] using a.add b
  | mul_X P i a =>
    fin_cases i
    · simpa using a.mul cos_t
    · simpa using a.mul sin_t

theorem formula (hc : Computable c) (P : Offsets.Formula) :
    AngularPoly c (fun e r _ _ => Offsets.value e r P) := by
  induction P using MvPolynomial.induction_on with
  | C q => simpa using rat (c := c) q
  | add P Q a b => simpa only [map_add] using a.add b
  | mul_X P i a =>
    cases i
    · simpa using a.mul index
    · simpa using a.mul (param hc)

end Stability.Isolation.Compiler.AngularPoly
